//! 让探针自己成为一个 Linux 程序：从命令行拿文字，调用探针，把结果印出来。
//!
//! 这一段也是直接写成机器码的，跟在探针的机器码后面。它只用三个系统调用里的两个：`write` 和 `exit`。
//! 它是给人试、给测试用的；探针正式的用法是编进别的程序里（[`crate::object`]）。

use wye_core::ty::Ty;

use crate::asm::{at, at2, Alu, Asm, Cc, Label, Reg::*};
use crate::lower::{words, R, TOO_LONG};
use crate::Native;

/// 参数个数不对。
const USAGE: i32 = 64;
/// 印不出去。
const IO: i32 = 74;

struct Show {
    a: Asm,
    /// 把 Rsi、Rdx 那一段写到标准输出。
    out: Label,
    /// 把 Rax 里的整数印成十进制。
    int: Label,
    lits: Vec<(Vec<u8>, Label)>,
}

/// 探针的机器码后面接上入口。交出整段机器码，和入口在第几个字节。
pub fn program(native: &Native) -> R<(Vec<u8>, usize)> {
    let mut a = Asm::new();
    a.bytes(&native.code);
    let probe = a.label_at(0);
    let (out, int) = (a.label(), a.label());
    let mut s = Show { a, out, int, lits: Vec::new() };
    let n = native.params.len() as i32;
    // 栈上留出来的：各段文字（每段两个字），后面是放结果的地方。
    let result = 16 * n;
    let room = (result + 8 * words(&native.ret)?.max(1) as i32 + 15) & !15;

    let start = s.a.pos();
    let (usage, too_long, broken, bye) = (s.a.label(), s.a.label(), s.a.label(), s.a.label());
    // 进来的时候 Rsp 指着参数的个数，后面是一个个指着参数的指针（头一个是程序自己的名字）。
    s.a.mov(Rbx, Rsp);
    s.a.alui_m(Alu::Cmp, at(Rbx, 0), n + 1);
    s.a.jcc(Cc::Ne, usage);
    s.a.alui(Alu::Sub, Rsp, room);
    for i in 0..n {
        // 参数以一个零字节结尾：数到它为止。
        let (again, end) = (s.a.label(), s.a.label());
        s.a.load(Rsi, at(Rbx, 16 + 8 * i));
        s.a.store(at(Rsp, 16 * i), Rsi);
        s.a.movi(Rdx, 0);
        s.a.bind(again);
        s.a.cmpbi(at2(Rsi, Rdx, 0), 0);
        s.a.jcc(Cc::E, end);
        s.a.alui(Alu::Add, Rdx, 1);
        s.a.jmp(again);
        s.a.bind(end);
        s.a.store(at(Rsp, 16 * i + 8), Rdx);
    }
    s.a.lea(Rdi, at(Rsp, 0));
    s.a.lea(Rsi, at(Rsp, result));
    s.a.call(probe);
    s.a.test(Rax, Rax);
    s.a.jcc(Cc::Ne, too_long);
    s.value(&native.ret, result)?;
    s.say("\n");
    s.a.movi(Rdi, 0);
    s.a.bind(bye);
    s.a.movi(Rax, 60);
    s.a.syscall();

    s.a.bind(too_long);
    s.a.alui(Alu::Cmp, Rax, TOO_LONG as i32);
    s.a.jcc(Cc::Ne, broken);
    s.say("TooLong\n");
    s.a.movi(Rdi, 1);
    s.a.jmp(bye);
    s.a.bind(broken);
    s.say("Broken\n");
    s.a.movi(Rdi, 2);
    s.a.jmp(bye);
    // 用法写到标准错误输出。
    let text = format!("用法：{} {}\n", native.name, native.params.iter().map(|max| format!("<文字，最长 {max} 字节>")).collect::<Vec<_>>().join(" "));
    let l = s.lit(&text);
    s.a.bind(usage);
    s.a.movi(Rax, 1);
    s.a.movi(Rdi, 2);
    s.a.lea_label(Rsi, l);
    s.a.movi(Rdx, text.len() as i64);
    s.a.syscall();
    s.a.movi(Rdi, i64::from(USAGE));
    s.a.jmp(bye);

    // 写出去。一次没写完就接着写；写不了就以 74 结束。
    let (again, done) = (s.a.label(), s.a.label());
    s.a.bind(s.out);
    s.a.bind(again);
    s.a.test(Rdx, Rdx);
    s.a.jcc(Cc::E, done);
    s.a.movi(Rax, 1);
    s.a.movi(Rdi, 1);
    s.a.syscall();
    s.a.movi(Rdi, i64::from(IO));
    s.a.alui(Alu::Cmp, Rax, 0);
    s.a.jcc(Cc::Le, bye);
    s.a.alu(Alu::Add, Rsi, Rax);
    s.a.alu(Alu::Sub, Rdx, Rax);
    s.a.jmp(again);
    s.a.bind(done);
    s.a.ret();

    // 整数：从个位往前，一位一位写进栈上的 32 个字节里。负数照它的绝对值写（最小的那个整数取相反数还是它自己，当无符号的数看正好对）。
    let (digits, plain) = (s.a.label(), s.a.label());
    s.a.bind(s.int);
    s.a.alui(Alu::Sub, Rsp, 32);
    s.a.lea(R8, at(Rsp, 32));
    s.a.mov(R9, Rax);
    s.a.test(Rax, Rax);
    s.a.jcc(Cc::Ns, digits);
    s.a.neg(Rax);
    s.a.bind(digits);
    s.a.movi(Rcx, 10);
    let next = s.a.here();
    s.a.movi(Rdx, 0);
    s.a.div(Rcx);
    s.a.alui(Alu::Add, Rdx, i32::from(b'0'));
    s.a.alui(Alu::Sub, R8, 1);
    s.a.storeb(at(R8, 0), Rdx);
    s.a.test(Rax, Rax);
    s.a.jcc(Cc::Ne, next);
    s.a.test(R9, R9);
    s.a.jcc(Cc::Ns, plain);
    s.a.alui(Alu::Sub, R8, 1);
    s.a.storebi(at(R8, 0), b'-');
    s.a.bind(plain);
    s.a.mov(Rsi, R8);
    s.a.lea(Rdx, at(Rsp, 32));
    s.a.alu(Alu::Sub, Rdx, R8);
    s.a.call(s.out);
    s.a.alui(Alu::Add, Rsp, 32);
    s.a.ret();

    let Show { mut a, lits, .. } = s;
    for (bytes, l) in &lits {
        a.bind(*l);
        a.bytes(bytes);
    }
    Ok((a.finish()?, start))
}

impl Show {
    fn lit(&mut self, text: &str) -> Label {
        if let Some((_, l)) = self.lits.iter().find(|(bytes, _)| bytes == text.as_bytes()) {
            return *l;
        }
        let l = self.a.label();
        self.lits.push((text.as_bytes().to_vec(), l));
        l
    }

    fn say(&mut self, text: &str) {
        let l = self.lit(text);
        self.a.lea_label(Rsi, l);
        self.a.movi(Rdx, text.len() as i64);
        self.a.call(self.out);
    }

    /// 印出栈上第 `off` 个字节开始的那个值。写法和 Rust 印元组、`Option`、`Result` 的一样；
    /// 文字是原样的字节夹在两个引号中间，不转义。程序自己定义的类型照 Wye 里造它的写法印：
    /// `Token { kind: Kind::Name, text: "x" }`、`Kind::Name`、`LexError::BadChar(0, 65)`。
    fn value(&mut self, ty: &Ty, off: i32) -> R<()> {
        match ty {
            Ty::Int => {
                self.a.load(Rax, at(Rsp, off));
                self.a.call(self.int);
            }
            Ty::Bool => self.either(off, "false", "true", None)?,
            Ty::Str => {
                self.say("\"");
                self.a.load(Rsi, at(Rsp, off));
                self.a.load(Rdx, at(Rsp, off + 8));
                self.a.call(self.out);
                self.say("\"");
            }
            Ty::Unit => self.say("()"),
            Ty::Option(inner) => self.either(off, "None", "Some(", Some((None, inner)))?,
            Ty::Result(ok, err) => self.either(off, "Ok(", "Err(", Some((Some(ok), err)))?,
            Ty::Tuple(items) => {
                self.say("(");
                let mut at = off;
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        self.say(", ");
                    }
                    self.value(item, at)?;
                    at += 8 * words(item)? as i32;
                }
                self.say(")");
            }
            Ty::Def(def) => {
                let tagged = def.variants().len() > 1;
                let end = self.a.label();
                for (k, v) in def.variants().iter().enumerate() {
                    let next = self.a.label();
                    if tagged {
                        self.a.alui_m(Alu::Cmp, at(Rsp, off), k as i32);
                        self.a.jcc(Cc::Ne, next);
                    }
                    let (open, close) = match (def.record(), v.fields.is_empty()) {
                        (true, _) => (format!("{} {{ ", def.name()), " }"),
                        (false, true) => (format!("{}::{}", def.name(), v.name), ""),
                        (false, false) => (format!("{}::{}(", def.name(), v.name), ")"),
                    };
                    self.say(&open);
                    let mut place = off + 8 * i32::from(tagged);
                    for (i, field) in v.fields.iter().enumerate() {
                        if i > 0 {
                            self.say(", ");
                        }
                        if let (true, Some(name)) = (def.record(), v.names.get(i)) {
                            self.say(&format!("{name}: "));
                        }
                        self.value(field, place)?;
                        place += 8 * words(field)? as i32;
                    }
                    self.say(close);
                    self.a.jmp(end);
                    self.a.bind(next);
                }
                self.a.bind(end);
            }
            other => return Err(format!("直接出机器码的后端里没有 {other} 这种值")),
        }
        Ok(())
    }

    /// 看标记：是 0 印 `zero`，不是 0 印 `one`；带着值的那一种，后面接着印里面的值和一个括号。
    fn either(&mut self, off: i32, zero: &str, one: &str, inner: Option<(Option<&Ty>, &Ty)>) -> R<()> {
        let (other, end) = (self.a.label(), self.a.label());
        self.a.alui_m(Alu::Cmp, at(Rsp, off), 0);
        self.a.jcc(Cc::Ne, other);
        self.say(zero);
        if let Some((Some(ty), _)) = inner {
            self.value(ty, off + 8)?;
            self.say(")");
        }
        self.a.jmp(end);
        self.a.bind(other);
        self.say(one);
        if let Some((_, ty)) = inner {
            self.value(ty, off + 8)?;
            self.say(")");
        }
        self.a.bind(end);
        Ok(())
    }
}
