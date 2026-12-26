//! 把核心表示逐句写成机器码。不做优化：一个表达式算完就放进内存里的一格，要用的时候再读出来。
//!
//! 内存只有一块，叫“帧”：进探针的时候在栈上开出来、清成零，Rbp 一直指着它的开头。
//! 每个变量在帧里有自己固定的一格，算到一半的值也是——没有递归，一个函数同一时刻只在跑一次，
//! 所以连函数的变量都不用每次调用另开一份。帧有多大是编译的时候就知道的数（[`Made::frame`]），
//! 探针跑起来用的栈就是它，再加上几个返回地址。
//!
//! 值在帧里怎么放（一个“字”是 8 个字节）：
//! - `Int`、`Bool`：一个字。
//! - `Str`：两个字，地址和字节数。它指着的是给进来的文字里的一截，或者写在程序里的文字（跟在机器码后面）。
//! - `Option<T>`：一个字的标记（0 是 `None`，1 是 `Some`），后面是 `T`。
//! - `Result<T, E>`：一个字的标记（0 是 `Ok`，1 是 `Err`），后面留出 `T` 和 `E` 里宽的那个。
//! - 元组：成员一个挨一个。`()` 不占地方。
//! - 数组 `[T; max N]`：一个字的个数，后面留出 N 个 `T`。
//! - 一串值（只有从文字里切出来的）：五个字，见 [`SEQ`]。
//!
//! 每次往帧里写，写的是哪一格、那一格有几个字都在手上（[`Slot`]），写之前比过：
//! 核心表示里的类型要是对不上，这里是拒绝编译，不是写到别处去。

use wye_core::ir::{BinOp, Block, Expr, ExprKind, Iter, LocalId, Pat, Program, Stmt, UnOp};
use wye_core::stdlib::{Func, Variant};
use wye_core::ty::Ty;

use crate::asm::{at, at2, Alu, Asm, Cc, Label, Mem, Reg, Reg::*};
use crate::rt::{Rt, PIECE, WALK};

pub type R<T> = Result<T, String>;

/// 帧最大这么多字节。再大就不编：探针是编进别的程序里的，不能悄悄吃掉它的栈。
pub const MAX_FRAME: u64 = 1 << 20;

/// 一串值占五个字：怎么切（0 按行，1 按分隔符）、文字的地址和字节数、分隔符的地址和字节数。
pub const SEQ: u64 = 5;

/// 探针交出结果时的三种说法（入口函数的返回值）。
pub const OK: u64 = 0;
/// 给的文字比契约里写的 `max` 长。
pub const TOO_LONG: u64 = 1;
/// 算术出了范围、下标越界、没有一支对得上。几丁核对过不会发生；万一核对错了，也只是没有结果。
pub const BROKEN: u64 = 2;

const ODD: &str = "核心表示里的类型对不上：几丁放行的程序不该这样，请报告";
const TOO_BIG: &str = "这个探针要的内存太大了：变量和算到一半的值加起来超过了 1 MB";

fn odd<T>() -> R<T> {
    Err(ODD.into())
}

/// 这种值占几个字。
pub fn words(ty: &Ty) -> R<u64> {
    let big = || TOO_BIG.to_string();
    Ok(match ty {
        Ty::Int | Ty::Bool => 1,
        Ty::Str => 2,
        Ty::Unit | Ty::Never => 0,
        Ty::Option(t) => words(t)?.checked_add(1).ok_or_else(big)?,
        Ty::Result(t, e) => words(t)?.max(words(e)?).checked_add(1).ok_or_else(big)?,
        Ty::Tuple(items) => items.iter().try_fold(0u64, |sum, t| sum.checked_add(words(t)?).ok_or_else(big))?,
        Ty::Array(t, max) => words(t)?.checked_mul(u64::from(*max)).and_then(|n| n.checked_add(1)).ok_or_else(big)?,
        Ty::Seq(t) if **t == Ty::Str => SEQ,
        other => return Err(format!("直接出机器码的后端里没有 {other} 这种值")),
    })
}

/// 帧里的一格：从第几个字节开始，有几个字。
#[derive(Clone, Copy, Debug)]
struct Slot {
    off: u32,
    words: u64,
}

impl Slot {
    /// 这一格里的一段：跳过 `skip` 个字，取 `words` 个字。出了这一格就不给。
    fn part(self, skip: u64, words: u64) -> R<Slot> {
        match skip.checked_add(words) {
            Some(end) if end <= self.words => Ok(Slot { off: self.off + 8 * skip as u32, words }),
            _ => odd(),
        }
    }

    /// 这一格里的第 `i` 个字。
    fn word(self, i: u64) -> R<Mem> {
        if i >= self.words {
            return odd();
        }
        Ok(at(Rbp, (self.off + 8 * i as u32) as i32))
    }
}

/// 一段可以被调用的代码：程序体，或者程序自己定义的一个函数。
#[derive(Clone, Copy)]
struct Unit {
    entry: Label,
    /// 交出值以后跳到这里。
    done: Label,
    /// 它交出来的值放在哪一格。
    ret: Slot,
}

/// 编出来的东西。
pub struct Made {
    /// 机器码。放在内存的哪里都能跑；入口就是第一个字节。
    pub code: Vec<u8>,
    /// 帧有多大（字节）。
    pub frame: u64,
    /// 从进入口到出来，栈最多往下长多少字节。
    pub stack: u64,
    /// 结果占几个字。
    pub out_words: u64,
}

struct Cx<'p> {
    p: &'p Program,
    a: Asm,
    rt: Rt,
    locals: Vec<Slot>,
    starts: Vec<LocalId>,
    /// 各个函数，最后一个是程序体。
    units: Vec<Unit>,
    /// 现在在编哪一个。只能调用排在前面的。
    unit: usize,
    /// 现在在哪几层循环里：（下一圈从哪里开始，出了循环去哪里）。
    loops: Vec<(Label, Label)>,
    /// 算到一半的值放在帧的后半段，用完就还。`top` 是下一个空着的字节，`high` 是用到过的最高处。
    top: u64,
    high: u64,
    /// 没有结果：跳到这里。
    broken: Label,
    /// 写在程序里的文字，放在机器码后面。
    lits: Vec<(Vec<u8>, Label)>,
}

fn take(next: &mut u64, words: u64) -> R<Slot> {
    let off = *next;
    *next = words.checked_mul(8).and_then(|bytes| off.checked_add(bytes)).filter(|end| *end <= MAX_FRAME).ok_or(TOO_BIG)?;
    Ok(Slot { off: off as u32, words })
}

pub fn compile(p: &Program) -> R<Made> {
    if p.is_fix() {
        return Err(format!("{} 是一项修复，不是探针：修复由节点解释执行，不出机器码", p.name));
    }
    if !p.is_probe() {
        return Err(format!("{} 是一项检查，不是探针：检查由节点解释执行，不出机器码", p.name));
    }
    if let Some((_, axiom)) = p.axioms().next() {
        return Err(format!("{} 用了公理 `{}`：直接出机器码的后端这一版还不收用了公理的探针（外面的代码怎么接还没有做），先用 wye rust", p.name, axiom.name));
    }
    let starts = p.starts().ok_or("函数的变量个数和变量表对不上")?;
    // 帧的前半段：每个变量一格，交结果的地方的地址一格，每个函数（和程序体）交出来的值各一格。
    let mut next = 0;
    let mut locals = Vec::with_capacity(p.locals.len());
    for l in &p.locals {
        locals.push(take(&mut next, words(&l.ty)?)?);
    }
    if p.params.len() > p.locals.len() || p.locals.iter().take(p.params.len()).any(|l| l.ty != Ty::Str) {
        return odd();
    }
    let out = take(&mut next, 1)?;
    let mut a = Asm::new();
    // 入口就是第一个字节：从这里跳到后面开帧的那一段（帧有多大，要等全部编完才知道）。
    let prologue = a.label();
    a.jmp(prologue);
    let mut units = Vec::with_capacity(p.funcs.len() + 1);
    for ret in p.funcs.iter().map(|f| &f.ret).chain([&p.ret]) {
        units.push(Unit { entry: a.label(), done: a.label(), ret: take(&mut next, words(ret)?)? });
    }
    let main = units[p.funcs.len()];
    let (rt, broken) = (Rt::new(&mut a), a.label());
    let mut cx = Cx { p, a, rt, locals, starts, units, unit: p.funcs.len(), loops: Vec::new(), top: next, high: next, broken, lits: Vec::new() };

    // 程序体。
    let finish = cx.a.label();
    cx.a.bind(main.entry);
    cx.block(&p.body, main.ret)?;
    cx.a.bind(main.done);
    cx.a.jmp(finish);
    // 各个函数。算到一半的值各用各的一段：调用的一方手里还拿着的，不会被它调用的函数踩掉。
    for (k, f) in p.funcs.iter().enumerate() {
        let unit = cx.units[k];
        cx.unit = k;
        cx.top = cx.high;
        cx.loops.clear();
        cx.a.bind(unit.entry);
        cx.block(&f.body, unit.ret)?;
        cx.a.bind(unit.done);
        cx.a.ret();
    }
    cx.rt.emit(&mut cx.a);

    // 入口：两个参数，照 System V 的约定在 Rdi、Rsi 里。
    // Rdi 指着各段文字（每段两个字：地址、字节数），Rsi 指着放结果的地方。
    let Cx { mut a, locals, high: frame, lits, .. } = cx;
    a.bind(prologue);
    a.push(Rbp);
    // 开出帧来。一个字一个字地压零：又清了零，又是从高往低一页一页碰过去的（有的系统要求栈这样长）。
    a.movi(Rcx, (frame / 8) as i64);
    let zero = a.here();
    a.push_zero();
    a.alui(Alu::Sub, Rcx, 1);
    a.jcc(Cc::Ne, zero);
    a.mov(Rbp, Rsp);
    a.store(out.word(0)?, Rsi);
    let too_long = a.label();
    for (i, max) in p.params.iter().enumerate() {
        let (slot, from) = (locals[i], 16 * i as i32);
        a.load(Rax, at(Rdi, from));
        a.store(slot.word(0)?, Rax);
        a.load(Rax, at(Rdi, from + 8));
        a.store(slot.word(1)?, Rax);
        a.movi(Rcx, *max as i64);
        a.alu(Alu::Cmp, Rax, Rcx);
        a.jcc(Cc::A, too_long);
    }
    a.jmp(main.entry);
    // 出口：结果搬到调用的一方给的地方，帧还回去。
    a.bind(finish);
    if main.ret.words > 0 {
        a.load(Rdi, out.word(0)?);
        a.lea(Rsi, main.ret.word(0)?);
        a.movi(Rcx, main.ret.words as i64);
        a.rep_movsq();
    }
    a.movi(Rax, OK as i64);
    let exit = a.here();
    // 不管是从多深的函数里出来的，栈都从帧的开头算起还回去。
    a.lea(Rsp, at(Rbp, frame as i32));
    a.pop(Rbp);
    a.ret();
    a.bind(too_long);
    a.movi(Rax, TOO_LONG as i64);
    a.jmp(exit);
    a.bind(broken);
    a.movi(Rax, BROKEN as i64);
    a.jmp(exit);
    for (bytes, l) in &lits {
        a.bind(*l);
        a.bytes(bytes);
    }
    // 帧之外压在栈上的：进来时存下的 Rbp；一个函数套一个函数调用下去，每层一个返回地址（只能调用排在前面的，最多套这么多层）；
    // 最里面再调用处理文字的那几段，最深的一条是“收进数组”：它的返回地址、它压的三个字、“切下一段”的返回地址和压的一个字、“找”的返回地址。
    let stack = frame + 8 * (1 + p.funcs.len() as u64 + 7);
    Ok(Made { code: a.finish()?, frame, stack, out_words: main.ret.words })
}

/// 交出一个字、直接留在 Rax 里的那几个函数。
fn tests(f: Func) -> bool {
    matches!(f, Func::StrIsEmpty | Func::StrStartsWith | Func::StrEndsWith | Func::StrContains | Func::StrEqIgnoreCase | Func::ArrayLen)
}

fn is_text(ty: &Ty) -> bool {
    matches!(ty, Ty::Str | Ty::Never)
}

fn is_cut(ty: &Ty) -> bool {
    matches!(ty, Ty::Seq(item) if **item == Ty::Str) || *ty == Ty::Never
}

impl Cx<'_> {
    // ── 帧 ────────────────────────────────────────────────

    /// 借一格放算到一半的值。还的办法是把 `top` 拨回借之前的位置。
    fn temp(&mut self, words: u64) -> R<Slot> {
        let slot = take(&mut self.top, words)?;
        self.high = self.high.max(self.top);
        Ok(slot)
    }

    fn local(&self, id: LocalId) -> R<Slot> {
        self.locals.get(id as usize).copied().ok_or_else(|| ODD.to_string())
    }

    /// 从帧里的一格搬到另一格。两格要么是同一格，要么不挨着。
    fn copy(&mut self, from: Slot, to: Slot, words: u64) -> R<()> {
        if words > from.words || words > to.words {
            return odd();
        }
        if words == 0 || from.off == to.off {
            return Ok(());
        }
        if words <= 4 {
            for i in 0..words {
                self.a.load(Rax, from.word(i)?);
                self.a.store(to.word(i)?, Rax);
            }
        } else {
            self.a.lea(Rsi, from.word(0)?);
            self.a.lea(Rdi, to.word(0)?);
            self.a.movi(Rcx, words as i64);
            self.a.rep_movsq();
        }
        Ok(())
    }

    /// 从 Rsi 指着的地方搬进帧里的一格。
    fn copy_in(&mut self, to: Slot, words: u64) -> R<()> {
        if words > to.words {
            return odd();
        }
        if words <= 4 {
            for i in 0..words {
                self.a.load(Rax, at(Rsi, 8 * i as i32));
                self.a.store(to.word(i)?, Rax);
            }
        } else {
            self.a.lea(Rdi, to.word(0)?);
            self.a.movi(Rcx, words as i64);
            self.a.rep_movsq();
        }
        Ok(())
    }

    /// 帧里的一段文字：地址读进 `ptr`，字节数读进 `len`。
    fn text(&mut self, ptr: Reg, len: Reg, from: Slot) -> R<()> {
        self.a.load(ptr, from.word(0)?);
        self.a.load(len, from.word(1)?);
        Ok(())
    }

    fn lit(&mut self, s: &str) -> Label {
        if let Some((_, l)) = self.lits.iter().find(|(bytes, _)| bytes == s.as_bytes()) {
            return *l;
        }
        let l = self.a.label();
        self.lits.push((s.as_bytes().to_vec(), l));
        l
    }

    // ── 语句 ──────────────────────────────────────────────

    fn block(&mut self, b: &Block, to: Slot) -> R<()> {
        let mark = self.top;
        for s in &b.stmts {
            self.stmt(s)?;
        }
        if let Some(e) = &b.tail {
            self.value(e, to)?;
        }
        self.top = mark;
        Ok(())
    }

    fn stmt(&mut self, s: &Stmt) -> R<()> {
        let mark = self.top;
        match s {
            // 最常见的一种：直接算进那个变量自己的一格里。
            Stmt::Let { pat: Pat::Bind(id), init, else_: None } => {
                let to = self.local(*id)?;
                self.value(init, to)?;
            }
            Stmt::Let { pat, init, else_ } => {
                let got = self.temp(words(&init.ty)?)?;
                self.value(init, got)?;
                match else_ {
                    None => self.pat(pat, &init.ty, got, self.broken)?,
                    Some(other) => {
                        let (missed, matched) = (self.a.label(), self.a.label());
                        self.pat(pat, &init.ty, got, missed)?;
                        self.a.jmp(matched);
                        self.a.bind(missed);
                        // 这一块一定会离开；万一没有，也不往下走。
                        let nothing = self.temp(words(&other.ty)?)?;
                        self.block(other, nothing)?;
                        self.a.jmp(self.broken);
                        self.a.bind(matched);
                    }
                }
            }
            Stmt::Assign { local, value } => {
                let to = self.local(*local)?;
                if to.words == 1 {
                    self.scalar(value)?;
                    self.a.store(to.word(0)?, Rax);
                } else {
                    // 右边可能正读着这个变量：先算完，再整个搬过去。
                    let got = self.temp(to.words)?;
                    self.value(value, got)?;
                    self.copy(got, to, to.words)?;
                }
            }
            Stmt::Expr(e) => {
                let nothing = self.temp(words(&e.ty)?)?;
                self.value(e, nothing)?;
            }
            Stmt::For { pat, iter: Iter::Range(lo, hi), body, .. } => {
                // 三格：数到几了、到几为止、交给循环体的那个数。
                let (i, end, item) = (self.temp(1)?, self.temp(1)?, self.temp(1)?);
                self.scalar(lo)?;
                self.a.store(i.word(0)?, Rax);
                self.scalar(hi)?;
                self.a.store(end.word(0)?, Rax);
                let (next, out) = (self.a.label(), self.a.label());
                let again = self.a.here();
                self.a.load(Rax, i.word(0)?);
                self.a.alu_m(Alu::Cmp, Rax, end.word(0)?);
                self.a.jcc(Cc::Ge, out);
                self.a.store(item.word(0)?, Rax);
                self.pat(pat, &Ty::Int, item, self.broken)?;
                self.round(body, next, out)?;
                self.a.bind(next);
                // 它比“到几为止”小，加一不会溢出。
                self.a.alui_m(Alu::Add, i.word(0)?, 1);
                self.a.jmp(again);
                self.a.bind(out);
            }
            Stmt::For { pat, iter: Iter::Each(all), body, .. } => match &all.ty {
                Ty::Array(member, max) => {
                    // 放数组的变量不可变：直接走它，不用先抄一份。
                    let array = match &all.kind {
                        ExprKind::Local(id) => self.local(*id)?,
                        _ => {
                            let got = self.temp(words(&all.ty)?)?;
                            self.value(all, got)?;
                            got
                        }
                    };
                    let width = words(member)?;
                    let (i, item) = (self.temp(1)?, self.temp(width)?);
                    self.a.storei(i.word(0)?, 0);
                    let (next, out) = (self.a.label(), self.a.label());
                    let again = self.a.here();
                    self.a.load(Rax, i.word(0)?);
                    self.a.alu_m(Alu::Cmp, Rax, array.word(0)?);
                    self.a.jcc(Cc::Ae, out);
                    self.member(array, width, *max, item)?;
                    self.pat(pat, member, item, self.broken)?;
                    self.round(body, next, out)?;
                    self.a.bind(next);
                    self.a.alui_m(Alu::Add, i.word(0)?, 1);
                    self.a.jmp(again);
                    self.a.bind(out);
                }
                ty if is_cut(ty) => {
                    // 抄一份来走：循环体里给原来那个变量赋值，不影响正在走的这一串。
                    let walk = self.walk(all)?;
                    let (next, out) = (self.a.label(), self.a.label());
                    self.a.bind(next);
                    self.a.lea(Rdi, walk.word(0)?);
                    self.a.call(self.rt.next);
                    self.a.test(Rax, Rax);
                    self.a.jcc(Cc::E, out);
                    self.pat(pat, &Ty::Str, walk.part(PIECE, 2)?, self.broken)?;
                    self.round(body, next, out)?;
                    self.a.jmp(next);
                    self.a.bind(out);
                }
                other => return Err(format!("直接出机器码的后端里 for 走不了 {other}")),
            },
        }
        self.top = mark;
        Ok(())
    }

    /// 循环体的一圈。
    fn round(&mut self, body: &Block, next: Label, out: Label) -> R<()> {
        self.loops.push((next, out));
        let nothing = self.temp(words(&body.ty)?)?;
        let done = self.block(body, nothing);
        self.loops.pop();
        done
    }

    /// 一串值算出来，放进“走到哪里了”的那 8 个字里，从头开始走。
    fn walk(&mut self, all: &Expr) -> R<Slot> {
        if !is_cut(&all.ty) {
            return odd();
        }
        let walk = self.temp(WALK)?;
        self.value(all, walk.part(0, SEQ)?)?;
        self.a.storei(walk.word(SEQ)?, 0);
        Ok(walk)
    }

    /// 数组的第 Rax 个成员搬进 `to`。Rax 不在范围里就没有结果。
    ///
    /// 几丁核对过下标不会越界；这里照数组里记的个数再比一遍，又照类型上写的最多几个比一遍——
    /// 后一道是为了不管个数那个字里是什么，读的都是这个数组自己的那一格。
    fn member(&mut self, array: Slot, width: u64, max: u32, to: Slot) -> R<()> {
        if array.words != width.checked_mul(u64::from(max)).and_then(|n| n.checked_add(1)).ok_or(TOO_BIG)? {
            return odd();
        }
        self.a.alu_m(Alu::Cmp, Rax, array.word(0)?);
        self.a.jcc(Cc::Ae, self.broken);
        self.a.alui(Alu::Cmp, Rax, max as i32);
        self.a.jcc(Cc::Ae, self.broken);
        self.a.imuli(Rax, Rax, (8 * width) as i32);
        self.a.lea(Rsi, at2(Rbp, Rax, array.off as i32 + 8));
        self.copy_in(to, width)
    }

    // ── 模式 ──────────────────────────────────────────────

    /// 拿帧里的一个值去对模式：对上了接着往下走（变量已经填好），对不上跳到 `miss`。
    fn pat(&mut self, p: &Pat, ty: &Ty, from: Slot, miss: Label) -> R<()> {
        // 走不到的地方：不用写什么。
        if *ty == Ty::Never {
            return Ok(());
        }
        match (p, ty) {
            (Pat::Wild, _) => {}
            (Pat::Bind(id), _) => {
                let to = self.local(*id)?;
                if to.words != words(ty)? {
                    return odd();
                }
                self.copy(from, to, to.words)?;
            }
            (Pat::Int(n), Ty::Int) => {
                self.a.movi(Rax, *n);
                self.a.alu_m(Alu::Cmp, Rax, from.word(0)?);
                self.a.jcc(Cc::Ne, miss);
            }
            (Pat::Bool(b), Ty::Bool) => {
                self.a.alui_m(Alu::Cmp, from.word(0)?, i32::from(*b));
                self.a.jcc(Cc::Ne, miss);
            }
            (Pat::Str(s), Ty::Str) => {
                let l = self.lit(s);
                self.text(Rsi, Rdx, from)?;
                self.a.lea_label(Rdi, l);
                self.a.movi(Rcx, s.len() as i64);
                self.a.call(self.rt.eq);
                self.a.test(Rax, Rax);
                self.a.jcc(Cc::E, miss);
            }
            (Pat::Variant(v, subs), Ty::Option(_) | Ty::Result(..)) => {
                let (tag, inner) = match (v, ty) {
                    (Variant::None, Ty::Option(_)) => (0, None),
                    (Variant::Some, Ty::Option(t)) => (1, Some(&**t)),
                    (Variant::Ok, Ty::Result(t, _)) => (0, Some(&**t)),
                    (Variant::Err, Ty::Result(_, e)) => (1, Some(&**e)),
                    _ => return odd(),
                };
                self.a.alui_m(Alu::Cmp, from.word(0)?, tag);
                self.a.jcc(Cc::Ne, miss);
                match (inner, subs.as_slice()) {
                    (None, []) => {}
                    (Some(t), [sub]) => self.pat(sub, t, from.part(1, words(t)?)?, miss)?,
                    _ => return odd(),
                }
            }
            (Pat::Tuple(subs), Ty::Unit) if subs.is_empty() => {}
            (Pat::Tuple(subs), Ty::Tuple(tys)) if subs.len() == tys.len() => {
                let mut skip = 0;
                for (sub, t) in subs.iter().zip(tys) {
                    let width = words(t)?;
                    self.pat(sub, t, from.part(skip, width)?, miss)?;
                    skip += width;
                }
            }
            (Pat::Or(subs), _) => {
                let hit = self.a.label();
                for sub in subs {
                    let next = self.a.label();
                    self.pat(sub, ty, from, next)?;
                    self.a.jmp(hit);
                    self.a.bind(next);
                }
                self.a.jmp(miss);
                self.a.bind(hit);
            }
            _ => return odd(),
        }
        Ok(())
    }

    // ── 表达式 ────────────────────────────────────────────

    /// 把 `e` 的值算进帧里的 `to` 那一格。
    fn value(&mut self, e: &Expr, to: Slot) -> R<()> {
        let width = words(&e.ty)?;
        if width > to.words {
            return odd();
        }
        match &e.kind {
            ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Unary(..) | ExprKind::Binary(..) => self.kept(e, width, to)?,
            ExprKind::Call(f, _) if tests(*f) => self.kept(e, width, to)?,
            ExprKind::Str(s) => {
                let l = self.lit(s);
                self.a.lea_label(Rax, l);
                self.a.store(to.word(0)?, Rax);
                self.a.movi(Rax, s.len() as i64);
                self.a.store(to.word(1)?, Rax);
            }
            ExprKind::Local(id) => {
                let from = self.local(*id)?;
                if from.words != width {
                    return odd();
                }
                self.copy(from, to, width)?;
            }
            ExprKind::Call(f, args) => self.call(*f, args, &e.ty, to)?,
            ExprKind::Invoke(k, args) => self.invoke(*k as usize, args, to)?,
            ExprKind::Make(v, args) => {
                let (tag, inner) = match (v, &e.ty) {
                    (Variant::None, Ty::Option(_)) => (0, None),
                    (Variant::Some, Ty::Option(t)) => (1, Some(&**t)),
                    (Variant::Ok, Ty::Result(t, _)) => (0, Some(&**t)),
                    (Variant::Err, Ty::Result(_, e)) => (1, Some(&**e)),
                    _ => return Err(format!("直接出机器码的后端里没有 {}", v.name())),
                };
                match (inner, args.as_slice()) {
                    (None, []) => {}
                    (Some(t), [x]) => self.value(x, to.part(1, words(t)?)?)?,
                    _ => return odd(),
                }
                self.a.storei(to.word(0)?, tag);
            }
            ExprKind::Field(inner, _) => return Err(format!("直接出机器码的后端里没有 {} 这种值", inner.ty)),
            ExprKind::Array(items) => {
                let Ty::Array(member, max) = &e.ty else { return odd() };
                if items.len() as u64 > u64::from(*max) {
                    return odd();
                }
                let item_width = words(member)?;
                for (i, item) in items.iter().enumerate() {
                    self.value(item, to.part(1 + i as u64 * item_width, item_width)?)?;
                }
                self.a.storei(to.word(0)?, items.len() as i32);
            }
            ExprKind::Index(id, index) => {
                let array = self.local(*id)?;
                let Some(Ty::Array(member, max)) = self.p.locals.get(*id as usize).map(|l| &l.ty) else { return odd() };
                self.scalar(index)?;
                self.member(array, words(member)?, *max, to)?;
            }
            ExprKind::Tuple(items) => {
                let mut skip = 0;
                for item in items {
                    let item_width = words(&item.ty)?;
                    self.value(item, to.part(skip, item_width)?)?;
                    skip += item_width;
                }
            }
            ExprKind::Block(b) => self.block(b, to)?,
            ExprKind::If(cond, then, other) => {
                let (no, end) = (self.a.label(), self.a.label());
                self.scalar(cond)?;
                self.a.test(Rax, Rax);
                self.a.jcc(Cc::E, no);
                self.block(then, to)?;
                self.a.jmp(end);
                self.a.bind(no);
                if let Some(other) = other {
                    self.value(other, to)?;
                }
                self.a.bind(end);
            }
            ExprKind::Match(subject, arms) => {
                let mark = self.top;
                // 先抄一份：条件里改原来那个变量，不影响正在对的这一个。
                let got = self.temp(words(&subject.ty)?)?;
                self.value(subject, got)?;
                let end = self.a.label();
                for arm in arms {
                    let next = self.a.label();
                    self.pat(&arm.pat, &subject.ty, got, next)?;
                    if let Some(guard) = &arm.guard {
                        self.scalar(guard)?;
                        self.a.test(Rax, Rax);
                        self.a.jcc(Cc::E, next);
                    }
                    self.value(&arm.body, to)?;
                    self.a.jmp(end);
                    self.a.bind(next);
                }
                // 没有一支对得上：类型核对过不会这样。
                self.a.jmp(self.broken);
                self.a.bind(end);
                self.top = mark;
            }
            ExprKind::Return(x) => {
                let unit = self.units[self.unit];
                self.value(x, unit.ret)?;
                self.a.jmp(unit.done);
            }
            ExprKind::Break => match self.loops.last() {
                Some((_, out)) => self.a.jmp(*out),
                None => return Err("离开了不存在的循环".into()),
            },
            ExprKind::Continue => match self.loops.last() {
                Some((next, _)) => self.a.jmp(*next),
                None => return Err("离开了不存在的循环".into()),
            },
        }
        Ok(())
    }

    /// 一个字的值：在 Rax 里算好，再放进去。
    fn kept(&mut self, e: &Expr, width: u64, to: Slot) -> R<()> {
        self.scalar(e)?;
        match width {
            0 => Ok(()),
            1 => {
                self.a.store(to.word(0)?, Rax);
                Ok(())
            }
            _ => odd(),
        }
    }

    /// 把一个整数或者布尔值算进 Rax。
    fn scalar(&mut self, e: &Expr) -> R<()> {
        match &e.kind {
            ExprKind::Int(n) => self.a.movi(Rax, *n),
            ExprKind::Bool(b) => self.a.movi(Rax, i64::from(*b)),
            ExprKind::Local(id) if matches!(e.ty, Ty::Int | Ty::Bool) => {
                let from = self.local(*id)?;
                self.a.load(Rax, from.word(0)?);
            }
            ExprKind::Unary(UnOp::Not, x) => {
                self.scalar(x)?;
                self.a.alui(Alu::Xor, Rax, 1);
            }
            ExprKind::Unary(UnOp::Neg, x) => {
                self.scalar(x)?;
                // 最小的那个整数没有相反数。
                self.a.neg(Rax);
                self.a.jcc(Cc::O, self.broken);
            }
            ExprKind::Binary(op, a, b) => self.binary(*op, a, b)?,
            ExprKind::Call(f, args) if tests(*f) => self.test(*f, args)?,
            _ => {
                let mark = self.top;
                let width = words(&e.ty)?;
                let got = self.temp(width)?;
                self.value(e, got)?;
                match width {
                    0 => {}
                    1 => self.a.load(Rax, got.word(0)?),
                    _ => return odd(),
                }
                self.top = mark;
            }
        }
        Ok(())
    }

    fn binary(&mut self, op: BinOp, a: &Expr, b: &Expr) -> R<()> {
        // 左边已经定了结果，右边就不看了。
        if let BinOp::And | BinOp::Or = op {
            let end = self.a.label();
            self.scalar(a)?;
            self.a.test(Rax, Rax);
            self.a.jcc(if op == BinOp::And { Cc::E } else { Cc::Ne }, end);
            self.scalar(b)?;
            self.a.bind(end);
            return Ok(());
        }
        let mark = self.top;
        match if a.ty == Ty::Never { &b.ty } else { &a.ty } {
            Ty::Str => {
                let (x, y) = (self.temp(2)?, self.temp(2)?);
                self.value(a, x)?;
                self.value(b, y)?;
                self.text(Rsi, Rdx, x)?;
                self.text(Rdi, Rcx, y)?;
                self.a.call(self.rt.eq);
                match op {
                    BinOp::Eq => {}
                    BinOp::Ne => self.a.alui(Alu::Xor, Rax, 1),
                    _ => return odd(),
                }
                self.top = mark;
                return Ok(());
            }
            Ty::Int | Ty::Bool | Ty::Never => {}
            _ => return odd(),
        }
        // 左边先放进帧里：算右边的时候寄存器都要用。
        let left = self.temp(1)?;
        self.scalar(a)?;
        self.a.store(left.word(0)?, Rax);
        self.scalar(b)?;
        self.a.mov(Rcx, Rax);
        self.a.load(Rax, left.word(0)?);
        self.top = mark;
        match op {
            BinOp::Add => {
                self.a.alu(Alu::Add, Rax, Rcx);
                self.a.jcc(Cc::O, self.broken);
            }
            BinOp::Sub => {
                self.a.alu(Alu::Sub, Rax, Rcx);
                self.a.jcc(Cc::O, self.broken);
            }
            BinOp::Mul => {
                self.a.imul(Rax, Rcx);
                self.a.jcc(Cc::O, self.broken);
            }
            BinOp::Div | BinOp::Rem => {
                // 除以零没有结果；最小的整数除以 -1 装不下，也没有（不拦的话处理器会直接报错，进程就没了）。
                let fine = self.a.label();
                self.a.test(Rcx, Rcx);
                self.a.jcc(Cc::E, self.broken);
                self.a.alui(Alu::Cmp, Rcx, -1);
                self.a.jcc(Cc::Ne, fine);
                self.a.movi(Rdx, i64::MIN);
                self.a.alu(Alu::Cmp, Rax, Rdx);
                self.a.jcc(Cc::E, self.broken);
                self.a.bind(fine);
                self.a.cqo();
                self.a.idiv(Rcx);
                if op == BinOp::Rem {
                    self.a.mov(Rax, Rdx);
                }
            }
            BinOp::BitOr => self.a.alu(Alu::Or, Rax, Rcx),
            BinOp::BitAnd => self.a.alu(Alu::And, Rax, Rcx),
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                self.a.alu(Alu::Cmp, Rax, Rcx);
                self.a.set(match op {
                    BinOp::Eq => Cc::E,
                    BinOp::Ne => Cc::Ne,
                    BinOp::Lt => Cc::L,
                    BinOp::Le => Cc::Le,
                    BinOp::Gt => Cc::G,
                    _ => Cc::Ge,
                });
            }
            BinOp::And | BinOp::Or => return odd(),
        }
        Ok(())
    }

    // ── 调用 ──────────────────────────────────────────────

    /// 几段文字各算进一格。
    fn texts<const N: usize>(&mut self, args: &[Expr]) -> R<[Slot; N]> {
        let mut slots = [Slot { off: 0, words: 0 }; N];
        if args.len() != N {
            return odd();
        }
        for (slot, arg) in slots.iter_mut().zip(args) {
            if !is_text(&arg.ty) {
                return odd();
            }
            *slot = self.temp(2)?;
            self.value(arg, *slot)?;
        }
        Ok(slots)
    }

    /// 标准库里交出一个字的那几个：结果留在 Rax。
    fn test(&mut self, f: Func, args: &[Expr]) -> R<()> {
        let mark = self.top;
        match f {
            Func::StrIsEmpty => {
                let [t] = self.texts(args)?;
                self.a.load(Rax, t.word(1)?);
                self.a.alui(Alu::Cmp, Rax, 0);
                self.a.set(Cc::E);
            }
            Func::StrStartsWith | Func::StrEndsWith | Func::StrEqIgnoreCase | Func::StrContains => {
                let [t, with] = self.texts(args)?;
                self.text(Rsi, Rdx, t)?;
                self.text(Rdi, Rcx, with)?;
                match f {
                    Func::StrStartsWith => self.a.call(self.rt.starts),
                    Func::StrEndsWith => self.a.call(self.rt.ends),
                    Func::StrEqIgnoreCase => self.a.call(self.rt.nocase),
                    _ => {
                        self.a.call(self.rt.find);
                        self.a.alui(Alu::Cmp, Rax, 0);
                        self.a.set(Cc::Ge);
                    }
                }
            }
            Func::ArrayLen => match args {
                // 问数组有几个成员，不用把它抄一份。
                [Expr { kind: ExprKind::Local(id), ty: Ty::Array(..), .. }] => {
                    let array = self.local(*id)?;
                    self.a.load(Rax, array.word(0)?);
                }
                [other] if matches!(other.ty, Ty::Array(..)) => {
                    let got = self.temp(words(&other.ty)?)?;
                    self.value(other, got)?;
                    self.a.load(Rax, got.word(0)?);
                }
                [other] if other.ty == Ty::Never => self.scalar(other)?,
                _ => return odd(),
            },
            _ => return odd(),
        }
        self.top = mark;
        Ok(())
    }

    /// 标准库里别的函数。只有处理文字的那些；别的到不了这里：几丁核对过探针不调用它们。
    fn call(&mut self, f: Func, args: &[Expr], ty: &Ty, to: Slot) -> R<()> {
        let mark = self.top;
        match f {
            Func::StrLines => {
                let [t] = args else { return odd() };
                if !is_text(&t.ty) {
                    return odd();
                }
                self.value(t, to.part(1, 2)?)?;
                self.a.storei(to.word(0)?, 0);
                self.a.storei(to.word(3)?, 0);
                self.a.storei(to.word(4)?, 0);
            }
            Func::StrSplit => {
                let [t, sep] = args else { return odd() };
                if !is_text(&t.ty) || !is_text(&sep.ty) {
                    return odd();
                }
                self.value(t, to.part(1, 2)?)?;
                self.value(sep, to.part(3, 2)?)?;
                self.a.storei(to.word(0)?, 1);
            }
            Func::StrTrim => {
                let [t] = self.texts(args)?;
                self.text(Rsi, Rdx, t)?;
                self.a.call(self.rt.trim);
                self.a.store(to.word(0)?, Rax);
                self.a.store(to.word(1)?, Rdx);
            }
            Func::StrParseInt => {
                let [t] = self.texts(args)?;
                self.text(Rsi, Rdx, t)?;
                self.a.call(self.rt.parse);
                self.a.store(to.word(0)?, Rax);
                self.a.store(to.word(1)?, Rdx);
            }
            Func::StrStripPrefix => {
                let [t, prefix] = self.texts(args)?;
                self.text(Rsi, Rdx, t)?;
                self.text(Rdi, Rcx, prefix)?;
                self.a.call(self.rt.starts);
                // 标记就是“是不是以它开头”。后面那一截只有是的时候才有人看。
                self.a.store(to.word(0)?, Rax);
                self.a.load(Rax, t.word(0)?);
                self.a.alu_m(Alu::Add, Rax, prefix.word(1)?);
                self.a.store(to.word(1)?, Rax);
                self.a.load(Rax, t.word(1)?);
                self.a.alu_m(Alu::Sub, Rax, prefix.word(1)?);
                self.a.store(to.word(2)?, Rax);
            }
            Func::StrSplitOnce => {
                let [t, sep] = self.texts(args)?;
                self.text(Rsi, Rdx, t)?;
                self.text(Rdi, Rcx, sep)?;
                self.a.call(self.rt.find);
                let (none, end) = (self.a.label(), self.a.label());
                self.a.alui(Alu::Cmp, Rax, 0);
                self.a.jcc(Cc::L, none);
                // Rax 是分隔符在第几个字节：前一截到它为止，后一截从它后面开始。
                self.a.storei(to.word(0)?, 1);
                self.a.load(Rcx, t.word(0)?);
                self.a.store(to.word(1)?, Rcx);
                self.a.store(to.word(2)?, Rax);
                self.a.alu_m(Alu::Add, Rax, sep.word(1)?);
                self.a.alu(Alu::Add, Rcx, Rax);
                self.a.store(to.word(3)?, Rcx);
                self.a.load(Rcx, t.word(1)?);
                self.a.alu(Alu::Sub, Rcx, Rax);
                self.a.store(to.word(4)?, Rcx);
                self.a.jmp(end);
                self.a.bind(none);
                self.a.storei(to.word(0)?, 0);
                self.a.bind(end);
            }
            Func::SeqNth => {
                let [all, n] = args else { return odd() };
                let walk = self.walk(all)?;
                let skip = self.temp(1)?;
                self.scalar(n)?;
                self.a.store(skip.word(0)?, Rax);
                self.a.lea(Rdi, walk.word(0)?);
                self.a.load(Rsi, skip.word(0)?);
                self.a.call(self.rt.nth);
                self.a.store(to.word(0)?, Rax);
                self.copy(walk.part(PIECE, 2)?, to.part(1, 2)?, 2)?;
            }
            Func::SeqCollect => {
                let [all, max] = args else { return odd() };
                // 交出来的是 `Option<[Str; max N]>`：标记、个数，然后是 N 个成员的地方。
                let room = match ty {
                    Ty::Option(array) => match &**array {
                        Ty::Array(member, room) if **member == Ty::Str => u64::from(*room),
                        _ => return odd(),
                    },
                    _ => return odd(),
                };
                let members = to.part(2, 2 * room)?;
                let walk = self.walk(all)?;
                let most = self.temp(1)?;
                self.scalar(max)?;
                self.a.store(most.word(0)?, Rax);
                self.a.lea(Rdi, walk.word(0)?);
                self.a.load(Rsi, most.word(0)?);
                self.a.lea(Rdx, at(Rbp, members.off as i32));
                self.a.movi(Rcx, room as i64);
                self.a.call(self.rt.collect);
                self.a.store(to.word(0)?, Rax);
                self.a.store(to.word(1)?, Rdx);
            }
            _ => return Err(format!("直接出机器码的后端里没有 {}", f.name())),
        }
        self.top = mark;
        Ok(())
    }

    /// 调用程序自己定义的第 `k` 个函数。
    fn invoke(&mut self, k: usize, args: &[Expr], to: Slot) -> R<()> {
        let (Some(f), Some(start), Some(unit)) = (self.p.funcs.get(k), self.starts.get(k).copied(), self.units.get(k).copied()) else { return odd() };
        // 只能调用排在前面的：几丁核对过，这里再看一眼。变量只有一份，靠的就是没有递归。
        if k >= self.unit || f.outside.is_some() || args.len() != f.params as usize {
            return odd();
        }
        let mark = self.top;
        // 参数先各算进借来的一格，都算完了再放进函数的变量里：算后一个参数的时候可能又调用了这个函数。
        let mut given = Vec::with_capacity(args.len());
        for (id, arg) in (start..).zip(args) {
            let param = self.local(id)?;
            let got = self.temp(param.words)?;
            self.value(arg, got)?;
            given.push((got, param));
        }
        for (got, param) in given {
            self.copy(got, param, param.words)?;
        }
        self.a.call(unit.entry);
        self.copy(unit.ret, to, unit.ret.words)?;
        self.top = mark;
        Ok(())
    }
}
