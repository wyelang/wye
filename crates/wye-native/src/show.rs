//! 让探针自己成为一个 Linux 程序：从命令行拿文字，调用探针，把结果印出来。
//!
//! 这一段也是直接写成机器码的，跟在探针的机器码后面。它只用两个系统调用：`write` 和 `exit`。
//! 它是给人试、给测试用的；探针正式的用法是编进别的程序里（[`crate::object`]）。
//!
//! 收一段文字、往一个字节的缓冲区里写的探针换一种样子（[`filter`]）：从标准输入读文字，把写进缓冲区的字节写到标准输出，多用一个系统调用 `read`。
//! 往外写的探针别的样子还是从命令行拿文字，结果后面接着印出各个缓冲区里写了什么。
//!
//! 探针要的栈比系统给的那一块的一半还多的时候，程序自己带一块（一段全是零、能读能写的内存），这里一进来就把栈指针换过去。

use wye_core::ty::Ty;

use crate::asm::{at, at2, Alu, Asm, Cc, Label, Reg::*};
use crate::lower::{words, R, TOO_LONG};
use crate::Native;

/// 参数个数不对。
const USAGE: i32 = 64;
/// 印不出去（从标准输入读的那一种，读不了也是）。
const IO: i32 = 74;
/// 给出了 `Err` 或者 `None`：只有从标准输入读的那一种分得出来。
const ERR: i32 = 3;
/// 读进来的不是 UTF-8。
const DATA: i32 = 65;

struct Show {
    a: Asm,
    /// 把 Rsi、Rdx 那一段写到标准输出（[`filter`] 里是标准错误输出）。
    out: Label,
    /// 把 Rax 里的整数印成十进制。
    int: Label,
    lits: Vec<(Vec<u8>, Label)>,
}

/// 探针的机器码后面接上入口。交出整段机器码、入口在第几个字节、从 `room` 开始的那一块内存要多大、这一段自己在栈上留了多少字节。
///
/// 往外面给的缓冲区里写的探针，缓冲区放在从 `room` 开始的那一块里（能读能写，系统给的时候全是零）：
/// 先是各个缓冲区的地址，一个挨一个，后面是缓冲区自己。没有缓冲区的探针用不到那一块。
/// `stack` 是自己带的栈的顶：给了，就先换过去再做别的。
pub fn program(native: &Native, room: u64, stack: Option<u64>) -> R<(Vec<u8>, usize, u64, u64)> {
    let (mut s, probe) = Show::after(native);
    let n = native.params.len() as i32;
    let small = |n: u64| i32::try_from(n).map_err(|_| "放不下".to_string());
    let place = |n: u64| i64::try_from(n).map_err(|_| "放不下".to_string());
    let (mut places, mut end) = (Vec::new(), room + 8 * native.outs.len() as u64);
    for out in &native.outs {
        places.push(place(end)?);
        end = out.words.checked_mul(8).and_then(|bytes| end.checked_add(bytes)).ok_or("放不下")?;
    }
    // 栈上留出来的：各段文字（每段两个字），后面是放结果的地方。
    // 有缓冲区要印的，再留一个字（印到第几个成员了）和最宽的那种成员的地方：成员是一个个抄到这里来印的。
    let result = 16 * n;
    let count = result + small(8 * words(&native.ret)?.max(1))?;
    let mut held = count;
    if !native.outs.is_empty() {
        let mut widest = 1;
        for out in &native.outs {
            widest = widest.max(if out.item == Ty::Byte { 1 } else { words(&out.item)? });
        }
        held += 8 + small(8 * widest)?;
    }
    let (member, held) = (count + 8, (held + 15) & !15);

    let start = s.a.pos();
    let (usage, too_long, broken, bye) = (s.a.label(), s.a.label(), s.a.label(), s.a.label());
    // 进来的时候 Rsp 指着参数的个数，后面是一个个指着参数的指针（头一个是程序自己的名字）。
    s.a.mov(Rbx, Rsp);
    s.a.alui_m(Alu::Cmp, at(Rbx, 0), n + 1);
    s.a.jcc(Cc::Ne, usage);
    if let Some(top) = stack {
        s.a.movi(Rsp, place(top)?);
    }
    s.a.alui(Alu::Sub, Rsp, held);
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
    // 各个缓冲区的地址写在那一块的开头；探针的第三个参数指着它们。
    if !places.is_empty() {
        s.a.movi(Rdx, place(room)?);
        for (i, at_) in places.iter().enumerate() {
            s.a.movi(Rax, *at_);
            s.a.store(at(Rdx, small(8 * i as u64)?), Rax);
        }
    }
    s.a.lea(Rdi, at(Rsp, 0));
    s.a.lea(Rsi, at(Rsp, result));
    s.a.call(probe);
    s.a.test(Rax, Rax);
    s.a.jcc(Cc::Ne, too_long);
    s.value(&native.ret, result)?;
    s.say("\n");
    // 各个缓冲区里写了什么，一行一个：`名字 = [成员, 成员]`。字节印成数。
    for (out, from) in native.outs.iter().zip(&places) {
        let (again, first, done) = (s.a.label(), s.a.label(), s.a.label());
        s.say(&format!("{} = [", out.name));
        s.a.storei(at(Rsp, count), 0);
        s.a.bind(again);
        s.a.load(Rax, at(Rsp, count));
        s.a.movi(Rcx, *from);
        s.a.alu_m(Alu::Cmp, Rax, at(Rcx, 0));
        s.a.jcc(Cc::Ae, done);
        // 个数那个字是探针写的。照类型上写的最多几个再比一遍：不管它是多少，读的都是这个缓冲区自己的那一块。
        s.a.alui(Alu::Cmp, Rax, small(u64::from(out.max))?);
        s.a.jcc(Cc::Ae, done);
        s.a.test(Rax, Rax);
        s.a.jcc(Cc::E, first);
        s.say(", ");
        s.a.bind(first);
        s.a.load(Rax, at(Rsp, count));
        s.a.movi(Rcx, *from);
        if out.item == Ty::Byte {
            s.a.loadb(Rax, at2(Rcx, Rax, 8));
            s.a.store(at(Rsp, member), Rax);
            s.value(&Ty::Int, member)?;
        } else {
            let width = words(&out.item)?;
            s.a.imuli(Rax, Rax, small(8 * width)?);
            s.a.lea(Rsi, at2(Rcx, Rax, 8));
            s.a.lea(Rdi, at(Rsp, member));
            s.a.movi(Rcx, place(width)?);
            s.a.rep_movsq();
            s.value(&out.item, member)?;
        }
        s.a.alui_m(Alu::Add, at(Rsp, count), 1);
        s.a.jmp(again);
        s.a.bind(done);
        s.say("]\n");
    }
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

    s.writer(s.out, 1, bye);
    s.integer();
    Ok((s.finish()?, start, if native.outs.is_empty() { 0 } else { end - room }, held as u64))
}

/// 从标准输入读、往标准输出写的那一种：探针正好收一段文字、往一个字节的缓冲区里写。
///
/// 读进来的、写出去的都放在从 `room` 开始的那一块内存里（能读能写，系统给的时候全是零）。
/// 交出整段机器码、入口在第几个字节、那一块要多大、这一段自己在栈上留了多少字节。`stack` 同 [`program`]。
///
/// 探针给出的结果印到标准错误输出，不混进写出去的字节里。给出 `Err`、`None` 的时候标准输出上一个字节也不写：
/// 接着用它的程序拿到的要么是完整的，要么什么都没有。
pub fn filter(native: &Native, room: u64, stack: Option<u64>) -> R<(Vec<u8>, usize, u64, u64)> {
    let ([max], [out]) = (&native.params[..], &native.outs[..]) else { return Err("这个探针不是收一段文字、往一个缓冲区里写".into()) };
    // 多留一个字节：读得满它，就是太长了。后面依次是：文字在哪里、多长，缓冲区在哪里，缓冲区自己。
    let texts = room + (max + 1).next_multiple_of(8);
    let buffer = texts + 24;
    let end = buffer + 8 * out.words;
    let place = |n: u64| i64::try_from(n).map_err(|_| "放不下".to_string());
    let (max, room_at, texts, buffer) = (i32::try_from(*max).map_err(|_| "放不下")?, place(room)?, place(texts)?, place(buffer)?);

    let (mut s, probe) = Show::after(native);
    let bytes_out = s.a.label();
    let (usage, io, too_long, not_text, broken, bye) = (s.a.label(), s.a.label(), s.a.label(), s.a.label(), s.a.label(), s.a.label());
    let start = s.a.pos();
    // 命令行上什么也不收。
    s.a.alui_m(Alu::Cmp, at(Rsp, 0), 1);
    s.a.jcc(Cc::Ne, usage);
    if let Some(top) = stack {
        s.a.movi(Rsp, place(top)?);
    }
    let held = (8 * words(&native.ret)?.max(1) as i32 + 15) & !15;
    s.a.alui(Alu::Sub, Rsp, held);

    // 读到完，或者读到比最长的还多一个字节。Rbx 是已经读了多少。
    let (again, read_all) = (s.a.label(), s.a.label());
    s.a.movi(Rbx, 0);
    s.a.bind(again);
    s.a.movi(Rsi, room_at);
    s.a.alu(Alu::Add, Rsi, Rbx);
    s.a.movi(Rdx, i64::from(max) + 1);
    s.a.alu(Alu::Sub, Rdx, Rbx);
    s.a.jcc(Cc::E, read_all);
    s.a.movi(Rax, 0);
    s.a.movi(Rdi, 0);
    s.a.syscall();
    s.a.alui(Alu::Cmp, Rax, 0);
    s.a.jcc(Cc::L, io);
    s.a.jcc(Cc::E, read_all);
    s.a.alu(Alu::Add, Rbx, Rax);
    s.a.jmp(again);
    s.a.bind(read_all);
    s.a.alui(Alu::Cmp, Rbx, max);
    s.a.jcc(Cc::A, too_long);
    // 探针收的是文字：不是 UTF-8 的不给它。
    s.a.movi(R8, room_at);
    s.a.mov(R9, R8);
    s.a.alu(Alu::Add, R9, Rbx);
    s.utf8(not_text);

    s.a.movi(Rdi, texts);
    s.a.movi(Rax, room_at);
    s.a.store(at(Rdi, 0), Rax);
    s.a.store(at(Rdi, 8), Rbx);
    s.a.movi(Rax, buffer);
    s.a.store(at(Rdi, 16), Rax);
    s.a.lea(Rsi, at(Rsp, 0));
    s.a.lea(Rdx, at(Rdi, 16));
    s.a.call(probe);
    s.a.test(Rax, Rax);
    s.a.jcc(Cc::Ne, broken);
    let failed = s.a.label();
    // 标记：`Ok` 是 0，`Some` 是 1；别的那一种就是没做成。
    let good = match native.ret {
        Ty::Result(..) => Some(0),
        Ty::Option(..) => Some(1),
        _ => None,
    };
    if let Some(tag) = good {
        s.a.alui_m(Alu::Cmp, at(Rsp, 0), tag);
        s.a.jcc(Cc::Ne, failed);
    }
    s.a.movi(Rsi, buffer);
    s.a.load(Rdx, at(Rsi, 0));
    s.a.alui(Alu::Add, Rsi, 8);
    s.a.call(bytes_out);
    s.value(&native.ret, 0)?;
    s.say("\n");
    s.a.movi(Rdi, 0);
    s.a.bind(bye);
    s.a.movi(Rax, 60);
    s.a.syscall();
    if good.is_some() {
        s.a.bind(failed);
        s.value(&native.ret, 0)?;
        s.say("\n");
        s.a.movi(Rdi, i64::from(ERR));
        s.a.jmp(bye);
    }
    let usage_text = format!("用法：{} < 要读的 > 写出来的（从标准输入读一段文字，最长 {max} 字节；命令行上什么也不收）\n", native.name);
    for (l, text, status) in [(too_long, "TooLong\n", TOO_LONG as i32), (broken, "Broken\n", 2), (not_text, "NotUtf8\n", DATA), (usage, usage_text.as_str(), USAGE)] {
        s.a.bind(l);
        s.say(text);
        s.a.movi(Rdi, i64::from(status));
        s.a.jmp(bye);
    }
    s.a.bind(io);
    s.a.movi(Rdi, i64::from(IO));
    s.a.jmp(bye);

    s.writer(s.out, 2, bye);
    s.writer(bytes_out, 1, bye);
    s.integer();
    Ok((s.finish()?, start, end - room, held as u64))
}

impl Show {
    /// 接在探针的机器码后面写；另外交出探针自己从哪里开始。
    fn after(native: &Native) -> (Show, Label) {
        let mut a = Asm::new();
        a.bytes(&native.code);
        let probe = a.label_at(0);
        let (out, int) = (a.label(), a.label());
        (Show { a, out, int, lits: Vec::new() }, probe)
    }

    /// 从 R8 到 R9（不含）是不是一段 UTF-8；不是就跳到 `bad`。认的和 Rust 的 `str` 一样：
    /// 不收绕远的写法，不收单独的半个代理，不收 U+10FFFF 以上的。
    fn utf8(&mut self, bad: Label) {
        const TAIL: (i64, i64) = (0x80, 0xBF);
        // Rcx：后面还该有几个字节；R10、R11：下一个字节最小、最大是多少。
        let set = |a: &mut Asm, (low, high): (i64, i64)| {
            a.movi(R10, low);
            a.movi(R11, high);
        };
        let a = &mut self.a;
        let (next, more, done) = (a.label(), a.label(), a.label());
        a.bind(next);
        a.alu(Alu::Cmp, R8, R9);
        a.jcc(Cc::Ae, done);
        a.loadb(Rax, at(R8, 0));
        a.alui(Alu::Add, R8, 1);
        a.alui(Alu::Cmp, Rax, 0x80);
        a.jcc(Cc::B, next);
        a.alui(Alu::Cmp, Rax, 0xC2);
        a.jcc(Cc::B, bad);
        a.alui(Alu::Cmp, Rax, 0xF5);
        a.jcc(Cc::Ae, bad);
        // 头一个字节小于多少的，后面跟几个；其中一个头字节对第二个字节另有说法。
        set(a, TAIL);
        a.movi(Rcx, 1);
        a.alui(Alu::Cmp, Rax, 0xE0);
        a.jcc(Cc::B, more);
        a.movi(Rcx, 2);
        for (first, second) in [(0xE0, (0xA0, 0xBF)), (0xED, (0x80, 0x9F))] {
            let other = a.label();
            a.alui(Alu::Cmp, Rax, first);
            a.jcc(Cc::Ne, other);
            set(a, second);
            a.bind(other);
        }
        a.alui(Alu::Cmp, Rax, 0xF0);
        a.jcc(Cc::B, more);
        a.movi(Rcx, 3);
        for (first, second) in [(0xF0, (0x90, 0xBF)), (0xF4, (0x80, 0x8F))] {
            let other = a.label();
            a.alui(Alu::Cmp, Rax, first);
            a.jcc(Cc::Ne, other);
            set(a, second);
            a.bind(other);
        }
        a.bind(more);
        a.alu(Alu::Cmp, R8, R9);
        a.jcc(Cc::Ae, bad);
        a.loadb(Rax, at(R8, 0));
        a.alui(Alu::Add, R8, 1);
        a.alu(Alu::Cmp, Rax, R10);
        a.jcc(Cc::B, bad);
        a.alu(Alu::Cmp, Rax, R11);
        a.jcc(Cc::A, bad);
        set(a, TAIL);
        a.alui(Alu::Sub, Rcx, 1);
        a.jcc(Cc::Ne, more);
        a.jmp(next);
        a.bind(done);
    }

    /// `l`：把 Rsi、Rdx 那一段写到第 `fd` 个文件。一次没写完就接着写；写不了就以 74 结束。
    fn writer(&mut self, l: Label, fd: i64, bye: Label) {
        let a = &mut self.a;
        let (again, done) = (a.label(), a.label());
        a.bind(l);
        a.bind(again);
        a.test(Rdx, Rdx);
        a.jcc(Cc::E, done);
        a.movi(Rax, 1);
        a.movi(Rdi, fd);
        a.syscall();
        a.movi(Rdi, i64::from(IO));
        a.alui(Alu::Cmp, Rax, 0);
        a.jcc(Cc::Le, bye);
        a.alu(Alu::Add, Rsi, Rax);
        a.alu(Alu::Sub, Rdx, Rax);
        a.jmp(again);
        a.bind(done);
        a.ret();
    }

    fn integer(&mut self) {
        let s = self;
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
    }

    /// 最后接上写在程序里的那些文字。
    fn finish(self) -> R<Vec<u8>> {
        let Show { mut a, lits, .. } = self;
        for (bytes, l) in &lits {
            a.bind(*l);
            a.bytes(bytes);
        }
        a.finish()
    }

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
