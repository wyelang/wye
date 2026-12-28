//! 把核心表示逐句写成机器码。不做优化：一个表达式算完就放进内存里的一格，要用的时候再读出来。
//!
//! 内存只有一块，叫“帧”：进探针的时候在栈上开出来、清成零，Rbp 一直指着它的开头。
//! 每个变量在帧里有自己固定的一格，算到一半的值也是——一个函数同一时刻只在跑一次，
//! 所以连函数的变量都不用每次调用另开一份。帧有多大是编译的时候就知道的数（[`Made::frame`]），
//! 探针跑起来用的栈就是它，再加上几个返回地址。
//!
//! 调用自己的函数（S25）是例外，帧里照旧只有它的一份：调用自己之前，把这一层还要用的东西（它的变量、
//! 算到一半的值、它交出值的那一格）压到栈上，里面那一层回来以后再放回去，见 [`Cx::invoke`]。
//! 它最多同时跑几层是写明的，所以压在栈上的最多有多少也是编译的时候就知道的数，算在 [`Made::stack`] 里。
//!
//! 值在帧里怎么放（一个“字”是 8 个字节）：
//! - `Int`、`Bool`：一个字。
//! - `Str`：两个字，地址和字节数。它指着的是给进来的文字里的一截，或者写在程序里的文字（跟在机器码后面）。
//! - `Option<T>`：一个字的标记（0 是 `None`，1 是 `Some`），后面是 `T`。
//! - `Result<T, E>`：一个字的标记（0 是 `Ok`，1 是 `Err`），后面留出 `T` 和 `E` 里宽的那个。
//! - 元组：成员一个挨一个。`()` 不占地方。
//! - 数组 `[T; max N]`：一个字的个数，后面留出 N 个 `T`。缓冲区（放在可变变量里的数组）也是这样摆，
//!   只是那个“个数”会变：往里加一个，先把成员写进去，再把个数加一。借给函数的时候东西不动，
//!   函数的那个参数只有一个字：缓冲区的地址。外面给的、探针往里写的缓冲区（S26）也一样，帧里只有它的地址。
//!   成员是字节的缓冲区，个数后面是一个挨一个的字节，凑满整数个字。
//! - 一串值（只有从文字里切出来的）：五个字，见 [`SEQ`]。
//!
//! 每次往帧里写，写的是哪一格、那一格有几个字都在手上（[`Slot`]），写之前比过：
//! 核心表示里的类型要是对不上，这里是拒绝编译，不是写到别处去。
//!
//! 公理（函数体在程序外面）是这段机器码唯一往外调用的地方，见 [`Cx::outside`]：
//! 参数和放结果的地方都在帧里，照 System V 的约定把两个地址交过去；回来以后，它交出来的值照契约一样一样看过才用。

use wye_core::ir::{BinOp, Block, Expr, ExprKind, FnContract, Function, Iter, LocalId, Outside, Pat, Program, Stmt, UnOp};
use wye_core::stdlib::{Field, Func, Variant};
use wye_core::ty::{Ty, TypeDef};

use crate::asm::{at, at2, Alu, Asm, Cc, Label, Mem, Reg, Reg::*};
use crate::rt::{Rt, PIECE, WALK};

pub type R<T> = Result<T, String>;

/// 帧最大这么多字节。再大就不编：探针是编进别的程序里的，不能悄悄吃掉它的栈。
///
/// 有缓冲区之前是 1 MB；一个缓冲区最多六万多个成员，一个成员几个字，1 MB 放不下一个，所以放到了 64 MB。
/// 帧是开在调用的一方的栈上的：帧大的探针，调用它的一方要自己备好这么大的栈（[`Made::stack`] 就是这个数）。
pub const MAX_FRAME: u64 = 1 << 26;

/// 一串值占五个字：怎么切（0 按行，1 按分隔符）、文字的地址和字节数、分隔符的地址和字节数。
pub const SEQ: u64 = 5;

/// 探针交出结果时的三种说法（入口函数的返回值）。
pub const OK: u64 = 0;
/// 给的文字比契约里写的 `max` 长。
pub const TOO_LONG: u64 = 1;
/// 算术出了范围、下标越界、没有一支对得上。几丁核对过不会发生；万一核对错了，也只是没有结果。
pub const BROKEN: u64 = 2;

const ODD: &str = "核心表示里的类型对不上：几丁放行的程序不该这样，请报告";
const TOO_BIG: &str = "这个探针要的内存太大了：变量和算到一半的值加起来超过了 64 MB";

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
        Ty::Array(t, max) => Cell::of(t)?.all(*max)?,
        Ty::Seq(t) if **t == Ty::Str => SEQ,
        // 自己定义的类型：只有一种情况的（struct）是成员一个挨一个；不止一种情况的，前面多一个字的标记（是第几种），
        // 后面留出各种情况里最宽的那一个。
        Ty::Def(def) => {
            let mut widest = 0u64;
            for k in 0..def.variants().len() {
                let (_, fields) = laid(def, k as u32)?;
                widest = widest.max(fields.iter().try_fold(0u64, |sum, t| sum.checked_add(words(t)?).ok_or_else(big))?);
            }
            widest.checked_add(u64::from(def.variants().len() > 1)).ok_or_else(big)?
        }
        other => return Err(format!("直接出机器码的后端里没有 {other} 这种值")),
    })
}

/// 数组的一个成员怎么摆：几个字，或者就一个字节（只有缓冲区有）。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Cell {
    Words(u64),
    Byte,
}

impl Cell {
    fn of(member: &Ty) -> R<Cell> {
        Ok(if *member == Ty::Byte { Cell::Byte } else { Cell::Words(words(member)?) })
    }

    /// 取出来、放进去的那个值，在帧里占几个字。
    fn value(self) -> u64 {
        match self {
            Cell::Words(n) => n,
            Cell::Byte => 1,
        }
    }

    /// 最多放 `max` 个的数组一共占几个字：一个字的个数，后面是各个成员。
    fn all(self, max: u32) -> R<u64> {
        match self {
            Cell::Words(n) => n.checked_mul(u64::from(max)),
            Cell::Byte => Some(u64::from(max).div_ceil(8)),
        }
        .and_then(|n| n.checked_add(1))
        .ok_or_else(|| TOO_BIG.into())
    }
}

/// 自己定义的类型的第 `k` 种情况怎么摆：成员从第几个字开始（有标记就是 1，没有是 0），各是什么类型。
pub fn laid(def: &TypeDef, k: u32) -> R<(u64, &[Ty])> {
    match def.variants().get(k as usize) {
        Some(v) => Ok((u64::from(def.variants().len() > 1), &v.fields)),
        None => odd(),
    }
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

/// 一个数组在哪里：从哪个寄存器指着的地方起跳过几个字节，一共几个字。多半就是帧里的一格；借来的缓冲区不在自己这里，
/// 帧里只放着它的地址，用之前先把地址读进 Rdx（[`Cx::reach`]）。
#[derive(Clone, Copy)]
struct Place {
    base: Reg,
    off: i32,
    words: u64,
}

impl Place {
    /// 头一个字：现在有几个成员。
    fn count(self) -> R<Mem> {
        if self.words == 0 {
            return odd();
        }
        Ok(at(self.base, self.off))
    }

    /// 从第一个成员起第 Rax 个字节。
    fn member(self) -> Mem {
        at2(self.base, Rax, self.off + 8)
    }
}

impl From<Slot> for Place {
    fn from(slot: Slot) -> Place {
        Place { base: Rbp, off: slot.off as i32, words: slot.words }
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
    /// 调用外面的函数的地方：（机器码里的第几个字节，是第几个函数）。那四个字节留着零，等接这段机器码的一方来填。
    pub outside: Vec<(usize, usize)>,
}

/// 调用公理时，参数里的一段文字：前面那几个标记都对得上的时候，它才在。
type Held = (Vec<(Mem, i32)>, Slot);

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
    /// 调用外面的函数之前，栈指针存在这一格里。没有用公理的探针没有这一格。
    rsp: Option<Slot>,
    /// 调用自己的函数各有一格：从外面调用的这一次，函数体还能再跑几遍。
    left: Vec<Option<Slot>>,
    /// 现在编的这个函数，算到一半的值是从帧的哪里开始放的。
    base: u64,
    /// 各个函数调用自己的时候，往栈上最多压几个字。
    saved: Vec<u64>,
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
    let starts = p.starts().ok_or("函数的变量个数和变量表对不上")?;
    for (k, axiom) in p.axioms() {
        // 它交出来的文字要能查出是从哪里来的：只能是从给它的文字里切的。一段文字都不给它，它就没有地方可切。
        let given = (starts[k]..starts[k] + axiom.params).any(|id| p.locals.get(id as usize).is_some_and(|l| l.ty.has_text()));
        if axiom.ret.has_text() && !given {
            return Err(format!(
                "{} 用了公理 `{}`：它交出文字，却没有一个带文字的参数。直接出机器码的后端只收“交出来的文字是从参数里切下来的”这一种——\
                 机器码后面没有 Rust 编译器看着，外面给的地址要能当场查出来历。这样的公理先用 wye rust",
                p.name, axiom.name
            ));
        }
    }
    // 帧的前半段：每个变量一格，交结果的地方的地址一格，每个函数（和程序体）交出来的值各一格。
    let mut next = 0;
    let mut locals = Vec::with_capacity(p.locals.len());
    for (id, l) in (0..).zip(&p.locals) {
        // 借来的缓冲区不在自己这里：只放它的地址。
        locals.push(take(&mut next, if borrowed(p, &starts, id) { 1 } else { words(&l.ty)? })?);
    }
    if p.outs != 0 && p.out_ids().any(|id| p.buffer(id).is_none()) {
        return odd();
    }
    if p.params.len() > p.locals.len() || p.locals.iter().take(p.params.len()).any(|l| l.ty != Ty::Str) {
        return odd();
    }
    let out = take(&mut next, 1)?;
    let rsp = if p.axioms().next().is_some() { Some(take(&mut next, 1)?) } else { None };
    let mut left = Vec::with_capacity(p.funcs.len());
    for f in &p.funcs {
        left.push(if f.recur.is_some() { Some(take(&mut next, 1)?) } else { None });
    }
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
    let mut cx = Cx { p, a, rt, locals, starts, units, unit: p.funcs.len(), loops: Vec::new(), top: next, high: next, broken, lits: Vec::new(), rsp, left, base: next, saved: vec![0; p.funcs.len()] };

    // 程序体。
    let finish = cx.a.label();
    cx.a.bind(main.entry);
    cx.block(&p.body, main.ret)?;
    cx.a.bind(main.done);
    cx.a.jmp(finish);
    // 各个函数。算到一半的值各用各的一段：调用的一方手里还拿着的，不会被它调用的函数踩掉。
    for (k, f) in p.funcs.iter().enumerate() {
        // 公理的函数体不在这里。
        if f.outside.is_some() {
            continue;
        }
        let unit = cx.units[k];
        cx.unit = k;
        cx.top = cx.high;
        cx.base = cx.top;
        cx.loops.clear();
        cx.a.bind(unit.entry);
        // 调用自己的函数：进来先看函数体还能不能再跑一遍。不能了就不跑，交出写明的那个值。
        if let Some(recur) = &f.recur {
            let Some(left) = cx.left.get(k).copied().flatten() else { return odd() };
            let run = cx.a.label();
            cx.a.alui_m(Alu::Cmp, left.word(0)?, 0);
            cx.a.jcc(Cc::Ne, run);
            cx.value(&recur.otherwise, unit.ret)?;
            cx.a.ret();
            cx.a.bind(run);
            cx.a.alui_m(Alu::Sub, left.word(0)?, 1);
        }
        cx.block(&f.body, unit.ret)?;
        cx.a.bind(unit.done);
        cx.a.ret();
    }
    cx.rt.emit(&mut cx.a);

    // 入口：两个参数，照 System V 的约定在 Rdi、Rsi 里。
    // Rdi 指着各段文字（每段两个字：地址、字节数），Rsi 指着放结果的地方。
    // 往外面给的缓冲区里写的探针多一个，在 Rdx 里：指着各个缓冲区的地址，一个挨一个。
    let Cx { mut a, locals, high: frame, lits, saved, .. } = cx;
    let outside = std::mem::take(&mut a.outside);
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
    // 外面给的缓冲区：先把个数清成零，不管里面原来有什么。
    for (i, id) in (0..).zip(p.out_ids()) {
        let slot = locals.get(id as usize).copied().ok_or(ODD)?;
        a.load(Rax, at(Rdx, 8 * i));
        a.store(slot.word(0)?, Rax);
        a.storei(at(Rax, 0), 0);
    }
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
    // 调用外面的函数比这条浅：为了对齐最多空出一个字，再加一个返回地址。它自己用多少栈不在这个数里——那是外面的代码，这里看不到。
    // 调用自己的函数最多同时跑写明的那么多层：每层一个返回地址；除了最里面那一层，每层调用自己之前还往栈上压了一份自己的东西。
    let (mut nested, mut kept) = (0u64, 0u64);
    for (f, words) in p.funcs.iter().zip(&saved).filter(|(f, _)| f.outside.is_none()) {
        let levels = if f.recur.is_some() { f.levels().ok_or(ODD)? } else { 1 };
        nested = nested.saturating_add(levels);
        kept = kept.saturating_add((levels - 1).saturating_mul(8).saturating_mul(*words));
    }
    let stack = (frame + 8 * (1 + nested + 7)).saturating_add(kept);
    if kept > 0 && stack > MAX_FRAME {
        return Err(format!("{} 里调用自己的函数要的栈太大了：每多跑一层，它的变量和算到一半的值就要在栈上另存一份，最深的时候加起来超过了 64 MB", p.name));
    }
    Ok(Made { code: a.finish()?, frame, stack, out_words: main.ret.words, outside })
}

/// 变量 `id` 是不是别人的缓冲区：放数组的可变变量，又是参数——函数借来的，或者外面给探针的。帧里只有它的地址。
fn borrowed(p: &Program, starts: &[LocalId], id: LocalId) -> bool {
    p.buffer(id).is_some() && (p.out_ids().contains(&id) || p.funcs.iter().zip(starts).any(|(f, start)| (*start..start.saturating_add(f.params)).contains(&id)))
}

/// 交出一个字、直接留在 Rax 里的那几个函数。
fn tests(f: Func) -> bool {
    matches!(f, Func::StrIsEmpty | Func::StrStartsWith | Func::StrEndsWith | Func::StrContains | Func::StrEqIgnoreCase | Func::ArrayLen | Func::StrLen)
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
            // 往缓冲区里加一个。要加的值先算好：它里面可能也在动这个缓冲区，个数要等它算完再读。
            Stmt::Push { local, value } => {
                let (cell, max) = self.buffer(*local)?;
                let got = self.temp(cell.value())?;
                self.value(value, got)?;
                let buffer = self.reach(*local)?;
                self.a.load(Rax, buffer.count()?);
                // 几丁核对过这时候还没满；这里照类型上写的最多几个再比一遍，写的只会是这个缓冲区自己的那一格。
                self.a.alui(Alu::Cmp, Rax, max as i32);
                self.a.jcc(Cc::Ae, self.broken);
                self.put(buffer, cell, max, got)?;
                self.a.alui_m(Alu::Add, buffer.count()?, 1);
            }
            // 改缓冲区里的一个成员。下标先算、值后算；下标算出来先放着，值算完再拿它去比。
            Stmt::Put { local, index, value } => {
                let (cell, max) = self.buffer(*local)?;
                let (i, got) = (self.temp(1)?, self.temp(cell.value())?);
                self.scalar(index)?;
                self.a.store(i.word(0)?, Rax);
                self.value(value, got)?;
                let buffer = self.reach(*local)?;
                self.a.load(Rax, i.word(0)?);
                // 改的只能是已经放进去的成员：照现在的个数比一遍（负数当成没有符号的数来比是个极大的数，一样过不去），
                // 又照类型上写的最多几个比一遍——和取成员时一样，后一道是多余的，故意留着。
                self.a.alu_m(Alu::Cmp, Rax, buffer.count()?);
                self.a.jcc(Cc::Ae, self.broken);
                self.a.alui(Alu::Cmp, Rax, max as i32);
                self.a.jcc(Cc::Ae, self.broken);
                self.put(buffer, cell, max, got)?;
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
                    let cell = Cell::of(member)?;
                    let (i, item) = (self.temp(1)?, self.temp(cell.value())?);
                    self.a.storei(i.word(0)?, 0);
                    let (next, out) = (self.a.label(), self.a.label());
                    let again = self.a.here();
                    self.a.load(Rax, i.word(0)?);
                    self.a.alu_m(Alu::Cmp, Rax, array.word(0)?);
                    self.a.jcc(Cc::Ae, out);
                    self.member(array.into(), cell, *max, item)?;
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
    fn member(&mut self, array: Place, cell: Cell, max: u32, to: Slot) -> R<()> {
        if array.words != cell.all(max)? {
            return odd();
        }
        self.a.alu_m(Alu::Cmp, Rax, array.count()?);
        self.a.jcc(Cc::Ae, self.broken);
        self.a.alui(Alu::Cmp, Rax, max as i32);
        self.a.jcc(Cc::Ae, self.broken);
        match cell {
            Cell::Words(width) => {
                self.a.imuli(Rax, Rax, (8 * width) as i32);
                self.a.lea(Rsi, array.member());
                self.copy_in(to, width)
            }
            // 一个字节，高位补零。
            Cell::Byte => {
                self.a.loadb(Rax, array.member());
                self.a.store(to.word(0)?, Rax);
                Ok(())
            }
        }
    }

    /// 缓冲区的一个成员怎么摆，最多放几个。
    fn buffer(&self, id: LocalId) -> R<(Cell, u32)> {
        match self.p.buffer(id) {
            Some((member, max)) => Ok((Cell::of(member)?, max)),
            None => odd(),
        }
    }

    /// 放数组的变量在哪里。借来的缓冲区：把它的地址从帧里读进 Rdx。
    /// 要在用它的前一刻才叫：算别的值的时候 Rdx 会被用掉，那个地址也只有自己的这一格里有。
    fn reach(&mut self, id: LocalId) -> R<Place> {
        let slot = self.local(id)?;
        if !borrowed(self.p, &self.starts, id) {
            return Ok(slot.into());
        }
        let Some(local) = self.p.locals.get(id as usize) else { return odd() };
        self.a.load(Rdx, slot.word(0)?);
        Ok(Place { base: Rdx, off: 0, words: words(&local.ty)? })
    }

    /// 把缓冲区 `id` 的地址放进 `to`：借给一次调用的就是这个。
    fn lend(&mut self, id: LocalId, to: Slot) -> R<()> {
        self.buffer(id)?;
        let from = self.local(id)?.word(0)?;
        if borrowed(self.p, &self.starts, id) {
            self.a.load(Rax, from);
        } else {
            self.a.lea(Rax, from);
        }
        self.a.store(to.word(0)?, Rax);
        Ok(())
    }

    /// 把帧里的 `from` 搬进数组的第 Rax 个成员。Rax 在不在范围里，调用的一方比过了。
    ///
    /// 成员是字节的：几丁核对过那个数在 0 到 255 里，这里再比一遍（负数当成没有符号的数来比是个极大的数，一样过不去）。
    fn put(&mut self, array: Place, cell: Cell, max: u32, from: Slot) -> R<()> {
        if array.words != cell.all(max)? || from.words < cell.value() {
            return odd();
        }
        let width = match cell {
            Cell::Words(width) => width,
            Cell::Byte => {
                self.a.load(Rcx, from.word(0)?);
                self.a.alui(Alu::Cmp, Rcx, 255);
                self.a.jcc(Cc::A, self.broken);
                self.a.storeb(array.member(), Rcx);
                return Ok(());
            }
        };
        self.a.imuli(Rax, Rax, (8 * width) as i32);
        self.a.lea(Rdi, array.member());
        if width <= 4 {
            for i in 0..width {
                self.a.load(Rcx, from.word(i)?);
                self.a.store(at(Rdi, 8 * i as i32), Rcx);
            }
        } else {
            self.a.lea(Rsi, from.word(0)?);
            self.a.movi(Rcx, width as i64);
            self.a.rep_movsq();
        }
        Ok(())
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
            (Pat::Variant(Variant::Of(k), subs), Ty::Def(def)) => {
                let (mut skip, fields) = laid(def, *k)?;
                if subs.len() != fields.len() {
                    return odd();
                }
                if skip == 1 {
                    self.a.alui_m(Alu::Cmp, from.word(0)?, *k as i32);
                    self.a.jcc(Cc::Ne, miss);
                }
                for (sub, t) in subs.iter().zip(fields) {
                    let width = words(t)?;
                    self.pat(sub, t, from.part(skip, width)?, miss)?;
                    skip += width;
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
            // 借出去的缓冲区不是值：地址由调用那里放（[`Cx::lend`]）。
            ExprKind::Lend(_) => return odd(),
            ExprKind::Call(f, args) => self.call(*f, args, &e.ty, to)?,
            ExprKind::Invoke(k, args) => self.invoke(*k as usize, args, to)?,
            ExprKind::Make(Variant::Of(k), args) => {
                let Ty::Def(def) = &e.ty else { return odd() };
                let (mut skip, fields) = laid(def, *k)?;
                if args.len() != fields.len() {
                    return odd();
                }
                let tagged = skip == 1;
                for (x, t) in args.iter().zip(fields) {
                    let part = words(t)?;
                    self.value(x, to.part(skip, part)?)?;
                    skip += part;
                }
                if tagged {
                    self.a.storei(to.word(0)?, *k as i32);
                }
            }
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
            // 取 struct 的一个成员：它在那一格里的哪一段是定好的，抄出来。
            ExprKind::Field(inner, Field::Part(i)) => {
                let Ty::Def(def) = &inner.ty else { return odd() };
                let (mut skip, fields) = laid(def, 0)?;
                if skip != 0 || *i as usize >= fields.len() {
                    return odd();
                }
                for t in &fields[..*i as usize] {
                    skip += words(t)?;
                }
                let mark = self.top;
                let from = match &inner.kind {
                    ExprKind::Local(id) => self.local(*id)?,
                    _ => {
                        let got = self.temp(words(&inner.ty)?)?;
                        self.value(inner, got)?;
                        got
                    }
                };
                self.copy(from.part(skip, width)?, to, width)?;
                self.top = mark;
            }
            ExprKind::Field(inner, _) => return Err(format!("直接出机器码的后端里没有 {} 这种值", inner.ty)),
            ExprKind::Array(items) => {
                let Ty::Array(member, max) = &e.ty else { return odd() };
                if items.len() as u64 > u64::from(*max) {
                    return odd();
                }
                match Cell::of(member)? {
                    Cell::Words(width) => {
                        for (i, item) in items.iter().enumerate() {
                            self.value(item, to.part(1 + i as u64 * width, width)?)?;
                        }
                    }
                    // 成员是字节的只有缓冲区，缓冲区开始总是空的。
                    Cell::Byte if items.is_empty() => {}
                    Cell::Byte => return odd(),
                }
                self.a.storei(to.word(0)?, items.len() as i32);
            }
            ExprKind::Index(id, index) => {
                let p = self.p;
                match p.locals.get(*id as usize).map(|l| &l.ty) {
                    Some(Ty::Array(member, max)) => {
                        self.scalar(index)?;
                        let from = self.reach(*id)?;
                        self.member(from, Cell::of(member)?, *max, to)?;
                    }
                    // 文字的第几个字节。几丁核对过不会越界；这里照这段文字现在有多少字节再比一遍
                    // （下标是负数的话，当成没有符号的数来比就是个极大的数，一样过不去）。
                    Some(Ty::Str) => {
                        let from = self.local(*id)?;
                        if from.words != 2 {
                            return odd();
                        }
                        self.scalar(index)?;
                        self.a.alu_m(Alu::Cmp, Rax, from.word(1)?);
                        self.a.jcc(Cc::Ae, self.broken);
                        self.a.load(Rcx, from.word(0)?);
                        self.a.loadb(Rax, at2(Rcx, Rax, 0));
                        self.a.store(to.word(0)?, Rax);
                    }
                    _ => return odd(),
                }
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
            // 有多少字节：就是这段文字的第二个字。
            Func::StrLen => {
                let [t] = self.texts(args)?;
                self.a.load(Rax, t.word(1)?);
            }
            Func::ArrayLen => match args {
                // 问数组有几个成员，不用把它抄一份。
                [Expr { kind: ExprKind::Local(id), ty: Ty::Array(..), .. }] => {
                    let array = self.reach(*id)?;
                    self.a.load(Rax, array.count()?);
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
            Func::StrSubstr => {
                let [t, start, len] = args else { return odd() };
                if !is_text(&t.ty) {
                    return odd();
                }
                let text = self.temp(2)?;
                self.value(t, text)?;
                let from = self.temp(1)?;
                self.scalar(start)?;
                self.a.store(from.word(0)?, Rax);
                self.scalar(len)?;
                let (none, end) = (self.a.label(), self.a.label());
                // Rcx 是从第几个字节起，Rax 是要几个字节：哪个是负数都没有。
                self.a.load(Rcx, from.word(0)?);
                self.a.alui(Alu::Cmp, Rcx, 0);
                self.a.jcc(Cc::L, none);
                self.a.alui(Alu::Cmp, Rax, 0);
                self.a.jcc(Cc::L, none);
                // 到第几个字节为止（Rdx）：加出来装不下、比文字长，都没有。
                self.a.mov(R9, Rax);
                self.a.alu(Alu::Add, Rax, Rcx);
                self.a.jcc(Cc::O, none);
                self.a.alu_m(Alu::Cmp, Rax, text.word(1)?);
                self.a.jcc(Cc::A, none);
                self.a.mov(Rdx, Rax);
                // R8 指着这一截的开头，R9 是它有多少字节。两头都不能切在半个字符上：
                // 那个位置上要是还有字节（不是文字的末尾），它不能是一个字符的后半截。这两个字节都在这段文字里，读得到。
                self.a.load(R8, text.word(0)?);
                self.a.alu(Alu::Add, R8, Rcx);
                let (head, tail) = (self.a.label(), self.a.label());
                self.a.alu_m(Alu::Cmp, Rcx, text.word(1)?);
                self.a.jcc(Cc::E, head);
                self.a.loadb(Rax, at(R8, 0));
                self.a.alui(Alu::And, Rax, 0xC0);
                self.a.alui(Alu::Cmp, Rax, 0x80);
                self.a.jcc(Cc::E, none);
                self.a.bind(head);
                self.a.alu_m(Alu::Cmp, Rdx, text.word(1)?);
                self.a.jcc(Cc::E, tail);
                self.a.loadb(Rax, at2(R8, R9, 0));
                self.a.alui(Alu::And, Rax, 0xC0);
                self.a.alui(Alu::Cmp, Rax, 0x80);
                self.a.jcc(Cc::E, none);
                self.a.bind(tail);
                self.a.storei(to.word(0)?, 1);
                self.a.store(to.word(1)?, R8);
                self.a.store(to.word(2)?, R9);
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
        // 只能调用排在前面的，或者——写明了最深几层、最多几次的函数——调用自己：几丁核对过，这里再看一眼。
        let again = k == self.unit && f.recur.is_some();
        if (k >= self.unit && !again) || args.len() != f.params as usize {
            return odd();
        }
        let mark = self.top;
        // 参数先各算进借来的一格，都算完了再放进函数的变量里：算后一个参数的时候可能又调用了这个函数。
        let mut given = Vec::with_capacity(args.len());
        // 借出去的、又是这一段代码自己的缓冲区：（地址放在哪一格，缓冲区在帧里的哪一格）。
        let mut own = Vec::new();
        for (id, arg) in (start..).zip(args) {
            let param = self.local(id)?;
            let got = self.temp(param.words)?;
            match arg.kind {
                ExprKind::Lend(from) if self.p.buffer(id).is_some() && self.p.buffer(id) == self.p.buffer(from) => {
                    self.lend(from, got)?;
                    if !borrowed(self.p, &self.starts, from) {
                        own.push((got, self.local(from)?));
                    }
                }
                _ if self.p.buffer(id).is_some() => return odd(),
                _ => self.value(arg, got)?,
            }
            given.push((got, param));
        }
        if let Some(recur) = &f.recur {
            // 深度。几丁核对过，这里再比一遍：从外面进来的在写明的范围里；调用自己的比这一层的小、不比下限小。
            // 同时在跑的层数因此到不了写明的那个数以上——栈最多用多少就是照它算的。
            let (Some((lo, hi)), Some((deep, now)), Some(left)) = (f.depths(), given.get(recur.depth as usize).copied(), self.left.get(k).copied().flatten()) else { return odd() };
            let (Ok(lo), Ok(hi), Ok(calls)) = (i32::try_from(lo), i32::try_from(hi), i32::try_from(recur.calls)) else { return odd() };
            if deep.words != 1 {
                return odd();
            }
            self.a.load(Rax, deep.word(0)?);
            if again {
                self.a.alu_m(Alu::Cmp, Rax, now.word(0)?);
                self.a.jcc(Cc::Ge, self.broken);
            } else {
                self.a.alui(Alu::Cmp, Rax, hi);
                self.a.jcc(Cc::G, self.broken);
            }
            self.a.alui(Alu::Cmp, Rax, lo);
            self.a.jcc(Cc::L, self.broken);
            if again {
                return self.again(k, start, f, unit, given, own, mark, to);
            }
            // 从外面进来：次数给足。
            self.a.storei(left.word(0)?, calls);
        }
        for (got, param) in given {
            self.copy(got, param, param.words)?;
        }
        match f.outside {
            Some(outside) => self.outside(k, f, outside, start, unit.ret)?,
            None => self.a.call(unit.entry),
        }
        self.copy(unit.ret, to, unit.ret.words)?;
        self.top = mark;
        Ok(())
    }

    /// 函数调用它自己。参数已经算好放在借来的格子里了（`given`），深度也比过了；`mark` 是算参数之前 `top` 在哪里。
    ///
    /// 帧里这个函数的东西只有一份，里面那一层会把它们都用掉。所以先把这一层回来以后还要用的压到栈上：
    /// 它的变量、到 `mark` 为止算到一半的值（再往上的此刻都是空的）、它交出值的那一格（这一层可能已经往里写了一半）。
    /// 里面那一层交出来的值先挪到一格借来的地方，东西都放回去了，再搬到要它的地方——那个地方多半就在刚放回去的东西里面。
    ///
    /// 借给里面那一层的要是这一层自己的缓冲区（`lent`）：帧里那一格里面那一层也要用，所以借出去的是压在栈上的那一份，
    /// 里面那一层往那里加；回来放回帧里的，就是加过以后的样子。
    #[allow(clippy::too_many_arguments)]
    fn again(&mut self, k: usize, start: LocalId, f: &Function, unit: Unit, given: Vec<(Slot, Slot)>, lent: Vec<(Slot, Slot)>, mark: u64, to: Slot) -> R<()> {
        let got = self.temp(unit.ret.words)?;
        // 这个函数的变量在帧里是挨着的。
        let own = match f.locals {
            0 => (0, 0),
            n => {
                let (first, last) = (self.local(start)?, self.local(start + n - 1)?);
                let end = u64::from(last.off) + 8 * last.words;
                (u64::from(first.off), end.checked_sub(u64::from(first.off)).ok_or(ODD)? / 8)
            }
        };
        let half = (self.base, mark.checked_sub(self.base).ok_or(ODD)? / 8);
        let regions = [own, half, (u64::from(unit.ret.off), unit.ret.words)];
        let total = regions.iter().map(|(_, words)| words).sum::<u64>();
        match self.saved.get_mut(k) {
            Some(most) => *most = (*most).max(total),
            None => return odd(),
        }
        for (off, words) in regions {
            self.save(off, words)?;
        }
        for (address, buffer) in lent {
            // 变量那一段是最先压的，在最高处：它的上面（更低的地方）压着另外两段。
            let skip = u64::from(buffer.off).checked_sub(own.0).filter(|skip| skip + 8 * buffer.words <= 8 * own.1).ok_or(ODD)?;
            let above = 8 * (total - own.1);
            self.a.mov(Rsi, Rsp);
            self.a.lea(Rax, at(Rsi, i32::try_from(above + skip).map_err(|_| TOO_BIG)?));
            self.a.store(address.word(0)?, Rax);
        }
        for (got, param) in given {
            self.copy(got, param, param.words)?;
        }
        self.a.call(unit.entry);
        self.copy(unit.ret, got, unit.ret.words)?;
        for (off, words) in regions.into_iter().rev() {
            self.restore(off, words)?;
        }
        self.copy(got, to, unit.ret.words)?;
        self.top = mark;
        Ok(())
    }

    /// 把帧里从第 `off` 个字节起的 `words` 个字压到栈上，高的先压：压完以后栈顶上是最低的那个字，顺序和帧里一样。
    /// 一个字一个字压，栈是一页一页往下碰过去的。
    fn save(&mut self, off: u64, words: u64) -> R<()> {
        let end = words.checked_mul(8).and_then(|bytes| off.checked_add(bytes)).filter(|end| *end <= MAX_FRAME).ok_or(ODD)?;
        if words <= 4 {
            for i in (0..words).rev() {
                self.a.load(Rax, at(Rbp, (off + 8 * i) as i32));
                self.a.push(Rax);
            }
            return Ok(());
        }
        self.a.lea(Rsi, at(Rbp, end as i32));
        self.a.movi(Rcx, words as i64);
        let next = self.a.here();
        self.a.alui(Alu::Sub, Rsi, 8);
        self.a.load(Rax, at(Rsi, 0));
        self.a.push(Rax);
        self.a.alui(Alu::Sub, Rcx, 1);
        self.a.jcc(Cc::Ne, next);
        Ok(())
    }

    /// 把 [`Cx::save`] 压上去的放回帧里原来的地方，栈还回去。
    fn restore(&mut self, off: u64, words: u64) -> R<()> {
        if words.checked_mul(8).and_then(|bytes| off.checked_add(bytes)).is_none_or(|end| end > MAX_FRAME) {
            return odd();
        }
        if words <= 4 {
            for i in 0..words {
                self.a.pop(Rax);
                self.a.store(at(Rbp, (off + 8 * i) as i32), Rax);
            }
            return Ok(());
        }
        self.a.mov(Rsi, Rsp);
        self.a.lea(Rdi, at(Rbp, off as i32));
        self.a.movi(Rcx, words as i64);
        self.a.rep_movsq();
        self.a.mov(Rsp, Rsi);
        Ok(())
    }

    // ── 外面的函数 ────────────────────────────────────────

    /// 调用第 `k` 个函数，它是一条公理：函数体在程序外面。参数已经放进它的那几个变量里了。
    ///
    /// 外面的函数照 System V 的约定收两个地址：
    ///
    /// ```c
    /// void wye_axiom_名字(const uint64_t *args, uint64_t *out);
    /// ```
    ///
    /// `args` 指着各个参数，一个挨一个，摆法和探针的结果一样；`out` 指着放结果的地方，进去之前清成了零。
    /// 这两个地址都在探针自己的帧里。
    ///
    /// 它是信着的，可它交出来的值回来以后要一样一样看过（不对就是没有结果）：
    /// 标记和布尔值只能是 0 或 1；数要在它保证的范围里、合它保证的每一条关系；文字不超过它说的最长多少，
    /// 而且**是从这一次给它的某一段文字里切下来的**、切在字符的边界上（空的文字不问来历，地址换成我们自己的）。
    /// 最后这一条比解释器和写成 Rust 的那一条路都严：那两边文字是有主的值，这里只有一个地址，不查就不知道它指着什么。
    fn outside(&mut self, k: usize, f: &Function, outside: Outside, start: LocalId, out: Slot) -> R<()> {
        let (Some(saved), Some(contract)) = (self.rsp, &f.contract) else { return odd() };
        if out.words != words(&f.ret)? || out.words == 0 {
            return odd();
        }
        // 参数就是这个函数的那几个变量：在帧里本来就一个挨一个。
        let mut held = Vec::new();
        let mut params = Vec::with_capacity(f.params as usize);
        for id in start..start + f.params {
            let (slot, Some(local)) = (self.local(id)?, self.p.locals.get(id as usize)) else { return odd() };
            if params.last().is_some_and(|last: &Slot| u64::from(last.off) + 8 * last.words != u64::from(slot.off)) {
                return odd();
            }
            texts_in(&local.ty, slot, &mut Vec::new(), &mut held)?;
            params.push(slot);
        }
        if out.words <= 4 {
            for i in 0..out.words {
                self.a.storei(out.word(i)?, 0);
            }
        } else {
            self.a.lea(Rdi, out.word(0)?);
            self.a.movi(Rcx, out.words as i64);
            self.a.movi(Rax, 0);
            self.a.rep_stosq();
        }
        // 约定要求调用的那一刻栈指针是 16 的倍数。它现在在哪里要看是从多深的函数里来的：先存下，压齐，回来再放回去。
        self.a.store(saved.word(0)?, Rsp);
        self.a.alui(Alu::And, Rsp, -16);
        self.a.lea(Rdi, params.first().map_or(Ok(at(Rbp, 0)), |first| first.word(0))?);
        self.a.lea(Rsi, out.word(0)?);
        self.a.call_outside(k);
        self.a.load(Rsp, saved.word(0)?);

        self.sound(&f.ret, out, outside.max, &held)?;
        self.promised(contract, f, &params, out)
    }

    /// 外面交出来的值，形状对不对：标记、布尔值、文字。不对就没有结果。
    fn sound(&mut self, ty: &Ty, got: Slot, max: Option<u64>, held: &[Held]) -> R<()> {
        if got.words != words(ty)? {
            return odd();
        }
        match ty {
            Ty::Int => {}
            Ty::Bool => {
                self.a.alui_m(Alu::Cmp, got.word(0)?, 1);
                self.a.jcc(Cc::A, self.broken);
            }
            Ty::Str => self.cut(got, max.ok_or(ODD)?, held)?,
            Ty::Option(inner) => {
                let end = self.a.label();
                self.a.alui_m(Alu::Cmp, got.word(0)?, 1);
                self.a.jcc(Cc::A, self.broken);
                // 比 1 小：是 None，后面的字不看。
                self.a.jcc(Cc::B, end);
                self.sound(inner, got.part(1, words(inner)?)?, max, held)?;
                self.a.bind(end);
            }
            Ty::Result(ok, err) => {
                let (other, end) = (self.a.label(), self.a.label());
                self.a.alui_m(Alu::Cmp, got.word(0)?, 1);
                self.a.jcc(Cc::A, self.broken);
                self.a.jcc(Cc::E, other);
                self.sound(ok, got.part(1, words(ok)?)?, max, held)?;
                self.a.jmp(end);
                self.a.bind(other);
                self.sound(err, got.part(1, words(err)?)?, max, held)?;
                self.a.bind(end);
            }
            Ty::Tuple(items) => {
                let mut skip = 0;
                for item in items {
                    let width = words(item)?;
                    self.sound(item, got.part(skip, width)?, max, held)?;
                    skip += width;
                }
            }
            _ => return odd(),
        }
        Ok(())
    }

    /// 外面交出来的一段文字：不超过 `max` 字节；不是空的，就得整个落在给它的某一段文字里面，两头都切在字符的边界上。
    fn cut(&mut self, got: Slot, max: u64, held: &[Held]) -> R<()> {
        let (empty, fine) = (self.a.label(), self.a.label());
        // R8 是它的地址，R9 是它的字节数。
        self.a.load(R9, got.word(1)?);
        self.a.movi(Rcx, i64::try_from(max).map_err(|_| ODD)?);
        self.a.alu(Alu::Cmp, R9, Rcx);
        self.a.jcc(Cc::A, self.broken);
        self.a.test(R9, R9);
        self.a.jcc(Cc::E, empty);
        self.a.load(R8, got.word(0)?);
        for (conds, text) in held {
            let next = self.a.label();
            for (tag, want) in conds {
                self.a.alui_m(Alu::Cmp, *tag, *want);
                self.a.jcc(Cc::Ne, next);
            }
            // 从这一段的开头数，它从第几个字节开始（地址在前面的话，减出来是个极大的数）；从那里到末尾还得装得下它。
            self.a.mov(Rax, R8);
            self.a.alu_m(Alu::Sub, Rax, text.word(0)?);
            self.a.load(Rcx, text.word(1)?);
            self.a.alu(Alu::Cmp, Rax, Rcx);
            self.a.jcc(Cc::A, next);
            self.a.alu(Alu::Sub, Rcx, Rax);
            self.a.alu(Alu::Cmp, R9, Rcx);
            self.a.jcc(Cc::A, next);
            // 在里面。头一个字节不能是一个字符的后半截；它后面要是还有字节，那一个也不能是。
            // 这两个字节都在给它的那段文字里，读得到。
            self.a.loadb(Rax, at(R8, 0));
            self.a.alui(Alu::And, Rax, 0xC0);
            self.a.alui(Alu::Cmp, Rax, 0x80);
            self.a.jcc(Cc::E, self.broken);
            self.a.alu(Alu::Cmp, R9, Rcx);
            self.a.jcc(Cc::E, fine);
            self.a.loadb(Rax, at2(R8, R9, 0));
            self.a.alui(Alu::And, Rax, 0xC0);
            self.a.alui(Alu::Cmp, Rax, 0x80);
            self.a.jcc(Cc::E, self.broken);
            self.a.jmp(fine);
            self.a.bind(next);
        }
        // 哪一段里都没有：不知道它指着什么。
        self.a.jmp(self.broken);
        self.a.bind(empty);
        // 空的文字没有人去读它指着的地方，可拿到结果的一方要的是一个正经的地址：换成我们自己的。
        let l = self.lit("");
        self.a.lea_label(Rax, l);
        self.a.store(got.word(0)?, Rax);
        self.a.bind(fine);
        Ok(())
    }

    /// 公理保证的事，在它这一次交出来的数上成不成立：结果的范围，和结果同参数之间的每一条关系。
    ///
    /// 关系是 `constant + result × 结果 + Σ 系数 × 参数 ≤ 0`。和解释器一样用两个字宽的数算、照同样的先后加；
    /// 两个字也装不下就当作不成立。
    fn promised(&mut self, c: &FnContract, f: &Function, params: &[Slot], out: Slot) -> R<()> {
        if c.ensures.is_none() && c.promises.is_empty() {
            return Ok(());
        }
        // 只有交出一个整数的能保证这些。
        if f.ret != Ty::Int {
            return odd();
        }
        if let Some(range) = c.ensures {
            self.a.load(Rax, out.word(0)?);
            self.a.movi(Rcx, range.lo);
            self.a.alu(Alu::Cmp, Rax, Rcx);
            self.a.jcc(Cc::L, self.broken);
            self.a.movi(Rcx, range.hi);
            self.a.alu(Alu::Cmp, Rax, Rcx);
            self.a.jcc(Cc::G, self.broken);
        }
        for rel in &c.promises {
            let mut terms = vec![(rel.result, out.word(0)?)];
            for (i, coef) in &rel.terms {
                match params.get(*i as usize) {
                    Some(param) if param.words == 1 => terms.push((*coef, param.word(0)?)),
                    _ => return odd(),
                }
            }
            // 加到哪里了：低的一个字在 R8，高的在 R9。
            self.a.movi(R8, rel.constant);
            self.a.movi(R9, if rel.constant < 0 { -1 } else { 0 });
            for (coef, value) in terms {
                self.a.movi(Rax, coef);
                self.a.load(Rcx, value);
                self.a.imul_wide(Rcx);
                self.a.alu(Alu::Add, R8, Rax);
                self.a.alu(Alu::Adc, R9, Rdx);
                self.a.jcc(Cc::O, self.broken);
            }
            // 不超过 0：是负的，或者两个字都是零。
            let fine = self.a.label();
            self.a.test(R9, R9);
            self.a.jcc(Cc::S, fine);
            self.a.jcc(Cc::Ne, self.broken);
            self.a.test(R8, R8);
            self.a.jcc(Cc::Ne, self.broken);
            self.a.bind(fine);
        }
        Ok(())
    }
}

/// 一个值里的各段文字，和它们各自在的条件（外面套着的 `Option`、`Result` 的标记是几）。
fn texts_in(ty: &Ty, at: Slot, conds: &mut Vec<(Mem, i32)>, out: &mut Vec<Held>) -> R<()> {
    if at.words != words(ty)? {
        return odd();
    }
    match ty {
        Ty::Str => out.push((conds.clone(), at)),
        Ty::Option(inner) => {
            conds.push((at.word(0)?, 1));
            texts_in(inner, at.part(1, words(inner)?)?, conds, out)?;
            conds.pop();
        }
        Ty::Result(ok, err) => {
            for (tag, inner) in [(0, ok), (1, err)] {
                conds.push((at.word(0)?, tag));
                texts_in(inner, at.part(1, words(inner)?)?, conds, out)?;
                conds.pop();
            }
        }
        Ty::Tuple(items) => {
            let mut skip = 0;
            for item in items {
                let width = words(item)?;
                texts_in(item, at.part(skip, width)?, conds, out)?;
                skip += width;
            }
        }
        _ => {}
    }
    Ok(())
}
