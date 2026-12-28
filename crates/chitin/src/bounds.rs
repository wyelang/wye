//! 第三层：一定终止，不会崩溃，最坏情况不超过契约里的预算。
//!
//! 照着程序的结构走一遍，每个值只记“最多是什么样”（[`Val`]），每一段代码只记“最多花多少”（[`Bill`]）：
//! 分支取贵的，循环当作转满。价目表在 `wye_core::cost`。前端没有给任何提示，这里从头算。
//!
//! 类型那一层已经核对过，所以值的样子和类型一定对得上；万一对不上，拒掉，不猜。
//!
//! 不带契约的函数没有单独的账：走到一处调用，就拿这一次的参数把函数体走一遍。类型那一层核对过函数之间不会绕成圈、
//! 展开以后不会太大，所以这样走一定走得完。
//!
//! 带契约的函数先单独走一遍（[`Once`]）：参数只当作契约里写的那样——整数在要求的范围里，文字不超过写明的长度。
//! 走到调用它的地方，核对这一次给的参数确实是那样，然后直接用那一遍的结果，不再进函数体。
//!
//! 范围说不清的地方（`hi - lo` 会不会是负的），程序可以带着理由来，见 `proof.rs`。这里一边走一边自己记变量之间的关系，
//! 碰到挂着理由的地方，照理由把记下的关系加起来，算出来的范围和原来的取重叠的部分。理由只核对，不找。
//!
//! 程序写明“关系里算上可变的变量”的（`Program::moving`）：可变的整数变量也进关系，到它下一次被赋值为止——
//! 赋值的地方把提到它的关系作废；进一个循环之前，把提到“循环体里会被赋值的变量”的关系都作废。
//! 要把一条关系带进循环里去，程序得带着不变式（[`wye_core::ir::Invariant`]），这里核对两件事：进循环时成立
//! （和理由一样，做乘法和加法）；转一圈以后还成立（循环变量加 1，每个计数器这一圈最多加多少、减多少取最不利的，
//! 式子没有变大）。不变式只在正式的那一遍算数；预跑的时候当它没有，所以可变整数的范围不靠它。
//!
//! 数组：值里记着它有几个成员。`a[i]` 要 `i` 不是负数、比成员的个数小——看范围看得出来就行；看不出来的，
//! 式子上要挂着理由（在一次式子里，放数组的变量代表它有几个成员）。数组占的内存不看走哪条路，
//! 照程序里写着的类型加起来（`wye_core::cost::array_bytes`），和读进来的文件算在同一个预算里。
//!
//! 缓冲区（S24）：放在可变变量里的数组，一开始是空的（第一层核对过它只有四种用法）。里面放的是什么不记，取出来的只按类型说；
//! 记的只有“现在有几个成员”——在一次式子里就是这个变量，范围一直是 0 到最多几个。所以往里加（要还没满）、取一个、
//! 改一个（下标要比现在的个数小）每一处都得挂着理由。加了一个以后，记下的关系不作废：原来说“个数”的，现在说的是“个数 − 1”，
//! 常数跟着挪（[`Run::grow`]）；过分岔的时候各支挪得不一样多，出来取最松的那个样子（[`Run::join`]）。

use wye_core::cost::{GRAIN, MAX_FILES, MAX_FILE_NAME, MAX_LISTENERS, MAX_MODE, MAX_NAME, MAX_PID, MAX_PORT, MAX_PROCS, SYSTEM};
use std::collections::{BTreeMap, HashSet};

use wye_core::ir::{BinOp, Block, Expr, ExprKind, FnContract, Function, Iter, LocalId, Need, Pat, Program, Proof, Rel, Stmt, UnOp, What};
use wye_core::rules::{HELD, MAX_ARRAY};
use wye_core::stdlib::{Field, Func, Variant};
use wye_core::ty::{Ty, TypeDef};
use wye_core::walk;

use crate::proof::{self, Form, Notes};

type R<T> = Result<T, String>;

/// 账的单位是“粒”：一步 64 粒，扫一个字节正好一粒。
const STEP: u128 = GRAIN as u128;
/// 扫文字不足 64 字节按一步收：往上取整，每次最多多收这么多粒。
const ROUND_UP: u128 = GRAIN as u128 - 1;

/// 核对。放行的话给出（最坏的步数，最多占的字节数：读进来的文件加上数组）。
pub fn check(p: &Program) -> R<(u64, u64)> {
    let (steps, bytes) = worst(p)?;
    let c = &p.contract;
    match c.steps {
        Some(l) if u128::from(l.value) >= steps => {}
        Some(l) => return Err(format!("最坏要 {steps} 步，契约只给了 {} 步", l.value)),
        None => return Err("契约里没有步数预算".into()),
    }
    match c.bytes {
        Some(l) if u128::from(l.value) >= bytes => {}
        Some(l) => return Err(format!("最多要占 {bytes} 字节，契约只给了 {} 字节", l.value)),
        None if bytes == 0 => {}
        None => return Err("契约里没有内存预算".into()),
    }
    if !c.total {
        return Err("契约里没有 total".into());
    }
    // 上面核对过了：两个数都不超过契约里的 64 位数字。
    Ok((steps as u64, bytes as u64))
}

fn worst(p: &Program) -> R<(u128, u128)> {
    // 任何一段文字都不会比这更长：文字只能来自文件、写在程序里的字面量、文件名、两张表里的名字、
    // 公理交出来的（照它写的最长多少），而且只能切短。
    let mut longest = p.params.iter().copied().fold(MAX_NAME, u64::max);
    longest = p.funcs.iter().filter_map(|f| f.outside.and_then(|o| o.max)).fold(longest, u64::max);
    walk::exprs(p, &mut |e| match &e.kind {
        ExprKind::Str(s) => longest = longest.max(s.len() as u64),
        ExprKind::Call(f @ (Func::FsRead | Func::FsReadDir), args) => {
            longest = longest.max(if *f == Func::FsReadDir { MAX_FILE_NAME } else { 0 });
            if let Some(ExprKind::Int(n)) = args.get(1).map(|a| &a.kind) {
                longest = longest.max(u64::try_from(*n).unwrap_or(0));
            }
        }
        _ => {}
    });
    let notes = Notes::read(p)?;
    let once = once(p, &notes, longest)?;
    // 可变整数的范围：先什么都不假设，预跑三遍，一遍比一遍窄。每一遍的结论单独都成立。
    let mut spans = vec![Span::ANY; p.locals.len()];
    for _ in 0..3 {
        let mut run = Run::new(p, longest, spans, false, &once, &notes);
        run.params()?;
        run.block(&p.body)?;
        spans = run.spans();
    }
    let mut run = Run::new(p, longest, spans, true, &once, &notes);
    run.params()?;
    let (_, mut bill) = run.block(&p.body)?;
    notes.all_used()?;
    let left: Vec<LocalId> = bill.by_len.iter().map(|(v, _)| *v).collect();
    run.settle(&left, &mut bill);
    // 数组占的：只看程序里写了哪些数组，和转几圈没有关系。
    let bytes = run.bytes.saturating_add(u128::from(wye_core::cost::array_bytes(p)));
    if bill.flat == u128::MAX || bytes >= u128::from(u64::MAX) {
        return Err("最坏情况大到算不出来".into());
    }
    Ok((bill.flat.div_ceil(STEP), bytes))
}

/// 带契约的函数单独走过一遍以后，记下来给调用的地方用的。
#[derive(Clone)]
struct Once {
    /// 固定花多少粒。
    flat: u128,
    /// 每个参数一项：它那段文字每个字节另收多少粒。
    by_param: Vec<u128>,
    /// 交出来的值。里面的文字，说得出来历的都是从某个参数里切出来的（`from` 是那个参数）。
    out: Val,
}

/// 带契约的函数各自单独走一遍，排在前面的先走（后面的会调用它们）。不带契约的那几项是 `None`。
/// `anywhere` 是整个程序里最长的一段文字。
fn once(p: &Program, notes: &Notes, anywhere: u64) -> R<Vec<Option<Once>>> {
    let mut done: Vec<Option<Once>> = Vec::new();
    // 每个函数里，连同它调用下去的，写着的最长的一段文字。
    let mut written: Vec<u64> = Vec::new();
    for (k, f) in p.funcs.iter().enumerate() {
        let mut most = 0u64;
        walk::exprs_in(&f.body, &mut |e| match &e.kind {
            ExprKind::Str(s) => most = most.max(s.len() as u64),
            ExprKind::Invoke(j, _) => most = most.max(written.get(*j as usize).copied().unwrap_or(0)),
            _ => {}
        });
        // 调用自己的函数：次数用完以后交出的那个值里写着的文字也算。
        if let Some(recur) = &f.recur {
            walk::exprs_of(&recur.otherwise, &mut |e| {
                if let ExprKind::Str(s) = &e.kind {
                    most = most.max(s.len() as u64);
                }
            });
        }
        // 公理没有函数体：它交出来的文字最长多少，是它自己写的那个数。
        written.push(f.outside.and_then(|o| o.max).map_or(most, |max| most.max(max)));
        let Some(c) = &f.contract else {
            done.push(None);
            continue;
        };
        // 公理：没有函数体可走。账是它自己说的那个数；交出来的值只知道类型、它保证的范围，
        // 和里面的文字最长多少（说不出是从哪里切出来的）。这几样都是信着的。
        if let Some(outside) = &f.outside {
            let mut out = Run::new(p, outside.max.unwrap_or(0), Vec::new(), true, &done, notes).any(&f.ret);
            if let (Some(promise), Val::Int(_)) = (&c.ensures, &out) {
                out = Val::Int(Span(promise.lo, promise.hi));
            }
            done.push(Some(Once { flat: u128::from(outside.steps).saturating_mul(STEP), by_param: vec![0; f.params as usize], out }));
            continue;
        }
        // 函数里的文字只能来自参数和写在函数里的字面量，而且只能切短：不会比这更长。
        // （函数碰不了系统，读不进别的文字：第二层在这之前核对过。）
        // 借来的缓冲区是个例外：里面放着的文字是别处放进去的，程序里哪一段都有可能。
        let start = p.starts().and_then(|s| s.get(k).copied()).unwrap_or(0);
        let borrows = (start..start.saturating_add(f.params)).any(|id| p.buffer(id).is_some_and(|(item, _)| item.has_text()));
        let longest = c.needs.iter().fold(if borrows { most.max(anywhere) } else { most }, |m, need| if let Need::Max(max) = need { m.max(*max) } else { m });
        let mut spans = vec![Span::ANY; p.locals.len()];
        for _ in 0..3 {
            let mut run = Run::new(p, longest, spans, false, &done, notes);
            run.alone(k, f, c)?;
            spans = run.spans();
        }
        let summary = Run::new(p, longest, spans, true, &done, notes).alone(k, f, c)?;
        done.push(Some(summary));
    }
    Ok(done)
}

// ── 值 ────────────────────────────────────────────────────

/// 一个整数的范围，两头都含。
#[derive(Clone, Copy, PartialEq)]
struct Span(i64, i64);

impl Span {
    const ANY: Span = Span(i64::MIN, i64::MAX);

    fn hull(self, o: Span) -> Span {
        Span(self.0.min(o.0), self.1.max(o.1))
    }
}

/// 一段文字：最长多少字节；是从哪个变量里的文字切出来的（长度不超过那个变量里的文字现在的长度）。
#[derive(Clone, Copy, PartialEq)]
struct Text {
    from: Option<LocalId>,
    max: u64,
}

#[derive(Clone)]
enum Val {
    /// 不会有值：离开了，或者是 `None` 里面那个不存在的成员。
    Void,
    /// 没什么可记的。
    Any,
    Int(Span),
    Str(Text),
    Opt(Box<Val>),
    Res(Box<Val>, Box<Val>),
    Tup(Vec<Val>),
    /// 每一项的样子；最多几项；从哪段文字里切出来的（端口表、进程表不是切出来的）。
    /// 目录下的一串文件没有“那段文字”，但各个文件的内容加起来有上限，也记在这里。
    Seq(Box<Val>, u64, Option<Text>),
    /// 数组：每个成员的样子；有几个成员。
    Arr(Box<Val>, Span),
    /// 自己定义的类型：每种情况一项，里面是这种情况各个成员的样子（不是这种情况的，成员都是 `Void`）。
    Form(Vec<Vec<Val>>),
}

const SHAPE: &str = "值的样子和类型对不上";

/// 两条路各给出一个值，合起来是什么样。
fn join(a: Val, b: Val) -> R<Val> {
    let text = |s: Text, t: Text| Text { from: if s.from == t.from { s.from } else { None }, max: s.max.max(t.max) };
    Ok(match (a, b) {
        (Val::Void, v) | (v, Val::Void) => v,
        (Val::Any, Val::Any) => Val::Any,
        (Val::Int(x), Val::Int(y)) => Val::Int(x.hull(y)),
        (Val::Str(s), Val::Str(t)) => Val::Str(text(s, t)),
        (Val::Opt(x), Val::Opt(y)) => Val::Opt(Box::new(join(*x, *y)?)),
        (Val::Arr(x, n), Val::Arr(y, m)) => Val::Arr(Box::new(join(*x, *y)?), n.hull(m)),
        (Val::Res(x, e), Val::Res(y, f)) => Val::Res(Box::new(join(*x, *y)?), Box::new(join(*e, *f)?)),
        (Val::Tup(xs), Val::Tup(ys)) if xs.len() == ys.len() => Val::Tup(xs.into_iter().zip(ys).map(|(x, y)| join(x, y)).collect::<R<_>>()?),
        (Val::Form(xs), Val::Form(ys)) if xs.len() == ys.len() && xs.iter().zip(&ys).all(|(x, y)| x.len() == y.len()) => {
            Val::Form(xs.into_iter().zip(ys).map(|(x, y)| x.into_iter().zip(y).map(|(x, y)| join(x, y)).collect::<R<_>>()).collect::<R<_>>()?)
        }
        (Val::Seq(x, n, s), Val::Seq(y, m, t)) => Val::Seq(Box::new(join(*x, *y)?), n.max(m), s.zip(t).map(|(s, t)| text(s, t))),
        _ => return Err(SHAPE.into()),
    })
}

/// 造一个自己定义的类型的值：第 `k` 种情况，成员是 `vals`；别的情况里没有值。
fn made(def: &TypeDef, k: u32, vals: Vec<Val>) -> R<Val> {
    let mut forms: Vec<Vec<Val>> = def.variants().iter().map(|v| vec![Val::Void; v.fields.len()]).collect();
    match forms.get_mut(k as usize) {
        Some(form) if form.len() == vals.len() => *form = vals,
        _ => return Err(SHAPE.into()),
    }
    Ok(Val::Form(forms))
}

/// `gone` 说“是”的变量出了作用域：值里不再提它们，只留下“最长多少”。
fn forget(v: &mut Val, gone: &dyn Fn(LocalId) -> bool) {
    let cut = |t: &mut Text| t.from = t.from.filter(|f| !gone(*f));
    match v {
        Val::Void | Val::Any | Val::Int(_) => {}
        Val::Str(t) => cut(t),
        Val::Opt(x) | Val::Arr(x, _) => forget(x, gone),
        Val::Res(x, e) => {
            forget(x, gone);
            forget(e, gone);
        }
        Val::Tup(items) => items.iter_mut().for_each(|i| forget(i, gone)),
        Val::Form(forms) => forms.iter_mut().flatten().for_each(|i| forget(i, gone)),
        Val::Seq(x, _, t) => {
            forget(x, gone);
            t.iter_mut().for_each(cut);
        }
    }
}

/// 对值里的每一段文字做一件事。
fn each_text(v: &mut Val, f: &mut dyn FnMut(&mut Text)) {
    match v {
        Val::Void | Val::Any | Val::Int(_) => {}
        Val::Str(t) => f(t),
        Val::Opt(x) | Val::Arr(x, _) => each_text(x, f),
        Val::Res(x, e) => {
            each_text(x, f);
            each_text(e, f);
        }
        Val::Tup(items) => items.iter_mut().for_each(|i| each_text(i, f)),
        Val::Form(forms) => forms.iter_mut().flatten().for_each(|i| each_text(i, f)),
        Val::Seq(x, _, t) => {
            each_text(x, f);
            t.iter_mut().for_each(f);
        }
    }
}

/// 值里提到 `piece` 的地方改成提 `whole`。`piece` 是从 `whole` 名下那段文字里切出来的一段，不会比它长。
fn adopt(v: &mut Val, piece: LocalId, whole: Option<LocalId>) {
    let swap = |t: &mut Text| {
        if t.from == Some(piece) {
            t.from = whole;
        }
    };
    match v {
        Val::Void | Val::Any | Val::Int(_) => {}
        Val::Str(t) => swap(t),
        Val::Opt(x) | Val::Arr(x, _) => adopt(x, piece, whole),
        Val::Res(x, e) => {
            adopt(x, piece, whole);
            adopt(e, piece, whole);
        }
        Val::Tup(items) => items.iter_mut().for_each(|i| adopt(i, piece, whole)),
        Val::Form(forms) => forms.iter_mut().flatten().for_each(|i| adopt(i, piece, whole)),
        Val::Seq(x, _, t) => {
            adopt(x, piece, whole);
            t.iter_mut().for_each(swap);
        }
    }
}

// ── 账 ────────────────────────────────────────────────────

/// 最多花多少粒：`flat + Σ 系数 × 某个变量里那段文字的长度`。
///
/// 长度不马上换成数字：一个文件切成的行再多、每行再长，加起来也不超过整个文件。循环那里靠这一条把账摊开。
/// 加和乘都停在最大值，不会绕回小数字。
#[derive(Clone, Default)]
struct Bill {
    flat: u128,
    by_len: Vec<(LocalId, u128)>,
}

impl Bill {
    fn of(flat: u128) -> Bill {
        Bill { flat, by_len: Vec::new() }
    }

    fn pay(&mut self, n: u128) {
        self.flat = self.flat.saturating_add(n);
    }

    fn pay_len(&mut self, v: LocalId, c: u128) {
        match self.by_len.iter_mut().find(|(w, _)| *w == v) {
            Some((_, old)) => *old = old.saturating_add(c),
            None if c > 0 => self.by_len.push((v, c)),
            None => {}
        }
    }

    fn add(&mut self, o: Bill) {
        self.pay(o.flat);
        o.by_len.into_iter().for_each(|(v, c)| self.pay_len(v, c));
    }

    /// 两笔里只会花一笔：每一项都取大的。
    fn or(mut self, o: Bill) -> Bill {
        self.flat = self.flat.max(o.flat);
        for (v, c) in o.by_len {
            match self.by_len.iter_mut().find(|(w, _)| *w == v) {
                Some((_, old)) => *old = c.max(*old),
                None => self.by_len.push((v, c)),
            }
        }
        self
    }

    fn take(&mut self, v: LocalId) -> u128 {
        self.by_len.iter().position(|(w, _)| *w == v).map_or(0, |i| self.by_len.swap_remove(i).1)
    }
}

// ── 走一遍 ────────────────────────────────────────────────

/// 记下的一条关系。提到的变量里有哪个后来被赋了值，它就作废：位置留着，理由里的编号不跟着变。
struct Fact {
    form: Form,
    dead: bool,
}

/// 正起着作用的一条不变式：表里的第几条，现在的样子（循环里是它自己；出了循环，循环变量换成了结尾）。
struct Held {
    k: u32,
    form: Form,
    dead: bool,
}

/// 走到一个分岔的地方（`if`、`match`、`let … else`）：各支从同一个样子出发，走完以后对起来——
/// 一条不变式在走得到头的每一支末尾都算数，出了分岔才算数。
struct Fork {
    /// 分岔的时候 `flips` 记到了第几笔、`held` 里有几条。
    from: usize,
    limit: usize,
    /// 哪几条（`held` 的第几个）在某一支里变过：分岔时作废没有；有没有哪个走得到头的支末尾是作废的；几个走得到头的支动过它。
    seen: BTreeMap<usize, (bool, bool, u32)>,
    /// 走得到头的有几支。
    live: u32,
    /// 分岔的时候 `shifts` 记到了第几笔。
    shifts: usize,
    /// 哪几条关系（`known` 的第几条）在某个走得到头的支里跟着缓冲区挪过：那几支末尾的常数里最小的；几个走得到头的支挪过它。
    grown: BTreeMap<usize, (i128, u32)>,
}

/// 正在走的一层循环：最多转几圈；循环体里被赋过值的变量，各自一圈里最多变多少。
struct Loop {
    rounds: u128,
    moved: BTreeMap<LocalId, Drift>,
    /// 上面那笔账里，有理由说明“第几条不变式过了那一句赋值还成立”的那些赋值占的部分：核对那一条不变式的时候不算它们。
    spared: BTreeMap<(u32, LocalId), Drift>,
    /// 这个循环带着的不变式（表里的第几条，循环里的样子）。
    entered: Vec<(u32, Form)>,
}

/// 一个变量在循环的一圈里最多减多少（不大于 0）、最多加多少（不小于 0）。
#[derive(Clone, Copy, Default)]
struct Drift {
    down: i128,
    up: i128,
    /// 有几处不是 `x += d`、`x -= d` 的赋值：那样的变成多少都有可能。
    wild: u64,
}

impl Drift {
    /// 再记一处赋值：累加的是加上 `lo` 到 `hi` 之间的数、在这一圈里最多执行 `times` 次；不是累加就是 `None`。
    fn more(&mut self, by: Option<(i128, i128)>, times: i128) {
        match by {
            Some((lo, hi)) => {
                self.down = self.down.saturating_add(lo.min(0).saturating_mul(times));
                self.up = self.up.saturating_add(hi.max(0).saturating_mul(times));
            }
            None => self.wild = self.wild.saturating_add(1),
        }
    }

    /// 去掉 `spared` 那一部分以后，系数是 `c` 的一项转一圈最多变大多少。说不出来（还有直接赋值的，或者数太大）是 `None`。
    fn worst(&self, spared: Drift, c: i128) -> Option<i128> {
        // 顶到头的数已经不准了，不能拿来减。
        if self.down == i128::MIN || self.up == i128::MAX || self.wild == u64::MAX || self.wild > spared.wild {
            return None;
        }
        let (down, up) = (self.down.checked_sub(spared.down)?, self.up.checked_sub(spared.up)?);
        (down <= 0 && up >= 0).then(|| Some(c.checked_mul(down)?.max(c.checked_mul(up)?)))?
    }
}

struct Run<'a> {
    program: &'a Program,
    longest: u64,
    /// 可变整数在整个程序里的范围。
    spans: Vec<Span>,
    /// 正式的一遍：算不出来、可能出错的地方要拒。预跑时不拒，当作“什么都可能”。
    strict: bool,
    /// 不可变的变量现在是什么样。
    vals: Vec<Option<Val>>,
    /// 变量里那段文字最长多少（只对当过 `Text::from` 的变量有意义）。
    len: Vec<u64>,
    /// 当过 `Text::from`、还没出作用域的变量。
    sources: Vec<LocalId>,
    /// 可变整数：直接赋过的值；所有累加合起来最多往下、往上推多远。
    set: Vec<Option<Span>>,
    pushed: Vec<(u128, u128)>,
    /// 因为条件而临时收窄的变量，原来的样子。
    undo: Vec<(LocalId, Option<Val>)>,
    /// 现在这一句最多执行几次。
    times: u128,
    bytes: u128,
    /// 各个函数的变量从哪个编号开始。
    starts: Vec<LocalId>,
    /// 正在走的每一层函数调用一项：它里面的 `return` 到现在为止交出过什么样的值。
    returned: Vec<Val>,
    /// 带契约的函数单独走过的结果。
    once: &'a [Option<Once>],
    /// 程序带来的理由。
    notes: &'a Notes<'a>,
    /// 走到这里记下的关系，每一条是“式子 ≤ 0”。出了记下它的那一段代码就扔掉。
    known: Vec<Fact>,
    /// 现在走的这个函数体（或者程序体）是从第几条关系开始记的。理由里说的第几条，从这里数。
    frame: usize,
    /// 正起着作用的不变式。和关系一样，出了那一段代码就扔掉；理由按“表里的第几条”来指。
    held: Vec<Held>,
    held_frame: usize,
    /// `held` 里哪一条算不算数变过（第几个，变之前作废没有），按先后记着：分岔的地方靠它把各支对起来。
    flips: Vec<(usize, bool)>,
    /// 表里的每一条不变式，最近一次放在 `held` 的第几个（用的时候再认是不是它）。
    place: Vec<usize>,
    /// 每个可变变量：哪些地方的关系提到了它（`true` 是 `held` 里的第几个，`false` 是 `known` 里的第几条）。
    /// 只管往里记，出了作用域的不清；作废的时候再认那个位置上还是不是提到它的关系。
    mentions: Vec<Vec<(bool, usize)>>,
    /// 跟着缓冲区加成员挪过常数的关系（`known` 的第几条，挪之前的常数），按先后记着：分岔的地方靠它把各支对起来。
    /// 那条关系出了作用域，这里的也跟着去掉。
    shifts: Vec<(usize, i128)>,
    /// 变量现在看不看得见，和看得见的有哪些（出了作用域的从后面去掉）。
    here: Vec<bool>,
    scope: Vec<LocalId>,
    /// 正在走的各层循环；现在这个函数体是从第几层开始的。
    loops: Vec<Loop>,
    loops_frame: usize,
    /// 正式的一遍里，`x = x + d` 的那个 `d` 算出来在什么范围里：盯着的是哪个表达式，看到了什么。
    watch: Option<*const Expr>,
    caught: Option<Span>,
    /// 单独走的是哪个函数；它交出来的值是哪几个表达式（只有契约里对结果有保证的才记）。
    alone: Option<usize>,
    results: HashSet<*const Expr>,
    /// 单独走的函数会调用自己的话：它是第几个，和它函数体里调用自己的那一处照什么算——
    /// 账只有“算次数用完以后交出的那个值”的那几粒（函数体的账在外面乘次数的时候算），交出来的值只知道类型和保证的范围。
    inside: Option<(usize, Once)>,
}

/// 理由说的范围（`None` 是那一头没有说）和算出来的范围取重叠的部分。不重叠，说明这里走不到：留着算出来的。
fn narrow((lo, hi): (i128, i128), said: (Option<i128>, Option<i128>)) -> (i128, i128) {
    let (low, high) = (said.0.map_or(lo, |l| l.max(lo)), said.1.map_or(hi, |h| h.min(hi)));
    if low <= high {
        (low, high)
    } else {
        (lo, hi)
    }
}

/// 函数交出来的值是哪几个表达式：函数体的最后一个值，每个 `return` 带的值；是 if、match、块的话，是它们各条路的最后一个值。
fn results(f: &Function) -> HashSet<*const Expr> {
    fn last(b: &Block, into: &mut HashSet<*const Expr>) {
        if let Some(e) = &b.tail {
            ends(e, into);
        }
    }
    fn ends(e: &Expr, into: &mut HashSet<*const Expr>) {
        match &e.kind {
            ExprKind::Block(b) => last(b, into),
            ExprKind::If(_, then, other) => {
                last(then, into);
                other.iter().for_each(|o| ends(o, into));
            }
            ExprKind::Match(_, arms) => arms.iter().for_each(|a| ends(&a.body, into)),
            ExprKind::Return(_) | ExprKind::Break | ExprKind::Continue => {}
            _ => {
                into.insert(std::ptr::from_ref(e));
            }
        }
    }
    let mut into = HashSet::new();
    last(&f.body, &mut into);
    walk::exprs_in(&f.body, &mut |e| {
        if let ExprKind::Return(value) = &e.kind {
            ends(value, &mut into);
        }
    });
    into
}

impl<'a> Run<'a> {
    fn new(program: &'a Program, longest: u64, spans: Vec<Span>, strict: bool, once: &'a [Option<Once>], notes: &'a Notes<'a>) -> Run<'a> {
        let n = program.locals.len();
        Run { program, longest, spans, strict, vals: vec![None; n], len: vec![0; n], sources: Vec::new(), set: vec![None; n], pushed: vec![(0, 0); n], undo: Vec::new(), times: 1, bytes: 0, starts: program.starts().unwrap_or_default(), returned: Vec::new(), once, notes, known: Vec::new(), frame: 0, held: Vec::new(), held_frame: 0, flips: Vec::new(), place: vec![0; program.invariants.len()], mentions: vec![Vec::new(); n], shifts: Vec::new(), here: vec![false; n], scope: Vec::new(), loops: Vec::new(), loops_frame: 0, watch: None, caught: None, alone: None, results: HashSet::new(), inside: None }
    }

    // ── 关系和理由 ────────────────────────────────────────

    /// 一个变量现在的范围。不可变的整数有；放数组的变量，说的是它有几个成员；不可变的变量里放着文字，说的是它有多少字节；
    /// 可变的整数是它在整个程序里的范围；缓冲区说的是它现在有几个成员：0 到最多几个；
    /// 别的当作什么都可能。
    fn span_now(&self, id: LocalId) -> (i64, i64) {
        match self.vals.get(id as usize) {
            Some(Some(Val::Int(Span(lo, hi)) | Val::Arr(_, Span(lo, hi)))) => (*lo, *hi),
            // 不可变的变量里放着文字：说的是它有多少字节。
            Some(Some(Val::Str(t))) if self.program.locals.get(id as usize).is_some_and(|l| !l.mutable) => (0, length(t.max)),
            _ => match (self.program.locals.get(id as usize), self.spans.get(id as usize)) {
                (Some(wye_core::ir::Local { mutable: true, ty: Ty::Array(_, max), .. }), _) => (0, i64::from(*max)),
                (Some(l), Some(Span(lo, hi))) if l.mutable && l.ty == Ty::Int => (*lo, *hi),
                _ => (i64::MIN, i64::MAX),
            },
        }
    }

    /// 记一条关系。没算出来的、里面没有变量的不记。
    fn note(&mut self, fact: Option<Form>) {
        if let Some(form) = fact.filter(|f| !f.parts.is_empty()) {
            self.mention(false, self.known.len(), &form);
            self.known.push(Fact { form, dead: false });
        }
    }

    /// 这条关系提到了哪些可变的变量，记下来：它们被赋值的时候好找到它。
    fn mention(&mut self, held: bool, at: usize, form: &Form) {
        let program = self.program;
        for id in form.parts.keys() {
            if program.locals.get(*id as usize).is_some_and(|l| l.mutable) {
                self.mentions[*id as usize].push((held, at));
            }
        }
    }

    /// 这个变量被赋了值：提到它的关系、不变式，从这里起都不算数了。
    fn forget(&mut self, id: LocalId) {
        let Some(places) = self.mentions.get_mut(id as usize).map(std::mem::take) else { return };
        let mut stay = Vec::new();
        for (held, at) in places {
            // 那个位置上现在也许已经是别的关系了（原来那条出了作用域）：提到这个变量的才作废。
            if !held {
                if let Some(fact) = self.known.get_mut(at) {
                    fact.dead |= fact.form.parts.contains_key(&id);
                }
            } else if self.held.get(at).is_some_and(|h| h.form.parts.contains_key(&id)) {
                self.turn(at, true);
                // 不变式以后也许重新起作用（见 [`Run::keep`]），到时候还得找得到它。
                stay.push((true, at));
            }
        }
        stay.sort_unstable();
        stay.dedup();
        self.mentions[id as usize] = stay;
    }

    /// 缓冲区 `id` 多了一个成员。提到它的不变式和别的赋值一样先作废（有理由说明“过了这一句还成立”的再恢复）。
    /// 记下的关系不用作废：原来说“个数”的，现在说的是“个数 − 1”——常数减去它的系数，接着算数。
    /// 挪过的记一笔，分岔的地方靠它把各支对起来（见 [`Run::arm`]、[`Run::join`]）。
    fn grow(&mut self, id: LocalId) {
        let Some(mut places) = self.mentions.get_mut(id as usize).map(std::mem::take) else { return };
        // 同一条关系只挪一次；那个位置上现在也许已经是别的关系了，提到这个变量的才算。
        places.sort_unstable();
        places.dedup();
        places.retain(|(held, at)| match held {
            true => self.held.get(*at).is_some_and(|h| h.form.parts.contains_key(&id)),
            false => self.known.get(*at).is_some_and(|f| f.form.parts.contains_key(&id)),
        });
        for &(held, at) in &places {
            if held {
                self.turn(at, true);
                continue;
            }
            let fact = &mut self.known[at];
            if fact.dead {
                continue;
            }
            let was = fact.form.flat;
            match fact.form.parts.get(&id).and_then(|c| was.checked_sub(*c)) {
                Some(flat) => {
                    fact.form.flat = flat;
                    self.shifts.push((at, was));
                }
                // 数大得装不下：这一条不要了。
                None => fact.dead = true,
            }
        }
        self.mentions[id as usize] = places;
    }

    /// 参数 `e` 要是一个借出去的缓冲区：调用回来，它只会变长，变长了多少不知道（函数能往里加、能改成员，不能往外拿；
    /// 函数自己再借给别人也一样）。所以“个数至少有多少”那一类的——个数前面的系数是负的——关系和不变式接着算数；
    /// 系数是正的，说的是“个数最多有多少”，从这里起不算数了。外面各层循环记一笔：这一句让它多了 0 到最多几个。
    fn lent(&mut self, e: &Expr) {
        let ExprKind::Lend(id) = e.kind else { return };
        let Some((_, max)) = self.program.buffer(id) else { return };
        let mut times: u128 = 1;
        for ring in self.loops[self.loops_frame..].iter_mut().rev() {
            ring.moved.entry(id).or_default().more(Some((0, i128::from(max))), i128::try_from(times).unwrap_or(i128::MAX));
            times = times.saturating_mul(ring.rounds);
        }
        for (held, at) in self.mentions.get(id as usize).cloned().unwrap_or_default() {
            // 那个位置上现在也许已经是别的关系了：看它现在的系数。
            let up = |form: &Form| form.parts.get(&id).is_some_and(|c| *c > 0);
            if held {
                if self.held.get(at).is_some_and(|h| up(&h.form)) {
                    self.turn(at, true);
                }
            } else if let Some(fact) = self.known.get_mut(at) {
                fact.dead |= up(&fact.form);
            }
        }
    }

    /// 说不清走没走的一段代码里（条件里有赋值的 `match` 的一支）跟着缓冲区挪过的关系：摆回原样，并且作废。
    /// `from` 是进去之前 `shifts` 记到第几笔。
    fn scrap(&mut self, from: usize) {
        let moved: Vec<(usize, i128)> = self.shifts.drain(from.min(self.shifts.len())..).collect();
        // 倒着来：同一条挪过几次的，最后摆回的是最早的样子。
        for (at, was) in moved.into_iter().rev() {
            if let Some(fact) = self.known.get_mut(at) {
                fact.form.flat = was;
                fact.dead = true;
            }
        }
    }

    /// `held` 的第 `at` 条从这里起作废（或者重新算数）。真的变了就记一笔。
    fn turn(&mut self, at: usize, dead: bool) {
        if let Some(h) = self.held.get_mut(at).filter(|h| h.dead != dead) {
            h.dead = dead;
            self.flips.push((at, !dead));
        }
    }

    /// 核对过“过了这一句赋值还成立”的不变式重新起作用。它原来那一条还在（赋值刚把它作废），就地恢复：
    /// 这样出了里面的花括号它还在，出了分岔由 [`Run::join`] 定它算不算数。
    fn revive(&mut self, k: u32, form: Form) {
        let at = self.place.get(k as usize).copied().filter(|at| *at >= self.held_frame && self.held.get(*at).is_some_and(|h| h.k == k && h.form == form));
        match at {
            Some(at) => self.turn(at, false),
            None => self.hold(k, form),
        }
    }

    /// 到了分岔的地方。要在 [`Run::mark`] 的同一个时候叫。
    fn fork(&self) -> Fork {
        Fork { from: self.flips.len(), limit: self.held.len(), seen: BTreeMap::new(), live: 0, shifts: self.shifts.len(), grown: BTreeMap::new() }
    }

    /// 一支走完了（已经退回到分岔时的 [`Run::mark`]）。`leaves`：这一支走不到头（一定会离开）。
    /// 记下这一支动过的不变式末尾算不算数，再把它们摆回分岔时的样子，好走下一支。
    fn arm(&mut self, fork: &mut Fork, leaves: bool) {
        let mut first: BTreeMap<usize, bool> = BTreeMap::new();
        for (at, was) in self.flips.drain(fork.from.min(self.flips.len())..) {
            if at < fork.limit {
                first.entry(at).or_insert(was);
            }
        }
        fork.live += u32::from(!leaves);
        for (at, was) in first {
            let Some(h) = self.held.get_mut(at) else { continue };
            let slot = fork.seen.entry(at).or_insert((was, false, 0));
            if !leaves {
                slot.1 |= h.dead;
                slot.2 += 1;
            }
            h.dead = slot.0;
        }
        // 这一支里跟着缓冲区挪过的关系也一样：走得到头的话记下末尾挪到了哪里，再摆回分岔时的样子。
        let mut moved: BTreeMap<usize, i128> = BTreeMap::new();
        for (at, was) in self.shifts.drain(fork.shifts.min(self.shifts.len())..) {
            moved.entry(at).or_insert(was);
        }
        for (at, was) in moved {
            let Some(fact) = self.known.get_mut(at) else { continue };
            if !leaves {
                let slot = fork.grown.entry(at).or_insert((fact.form.flat, 0));
                slot.0 = slot.0.min(fact.form.flat);
                slot.1 += 1;
            }
            fact.form.flat = was;
        }
    }

    /// 各支都走完了：一条不变式，只要有一个走得到头的支末尾它是作废的（没动过它的支，末尾就是分岔时的样子），
    /// 出了分岔就作废；每一支都走不到头的，后面反正走不到，照分岔时的样子。
    fn join(&mut self, fork: Fork) {
        for (at, (was, dead, touched)) in fork.seen {
            let now = if fork.live == 0 { was } else { dead || (touched < fork.live && was) };
            self.turn(at, now);
        }
        // 跟着缓冲区挪过的关系：各支往里加的个数不一样，挪得就不一样多。出了分岔取常数最小的那个样子——
        // 它比哪一支末尾的都松，所以从哪一支走过来都成立（没动过它的支，末尾就是分岔时的样子）。
        for (at, (low, touched)) in fork.grown {
            let Some(fact) = self.known.get_mut(at).filter(|_| fork.live > 0) else { continue };
            let flat = if touched < fork.live { low.min(fact.form.flat) } else { low };
            if flat != fact.form.flat {
                self.shifts.push((at, fact.form.flat));
                fact.form.flat = flat;
            }
        }
    }

    /// 一段不一定会走、也说不清走几遍的代码（循环体、条件里有赋值的 `match` 的一支）走完了：
    /// 里面动过的不变式（进去和出来不一样的，或者在分岔外面动过的），出来一律作废。`from`、`limit` 是进去之前 `flips` 记到第几笔、`held` 里有几条。
    fn shut(&mut self, from: usize, limit: usize) {
        let touched: Vec<usize> = self.flips.iter().skip(from).map(|(at, _)| *at).filter(|at| *at < limit).collect();
        touched.into_iter().for_each(|at| self.turn(at, true));
    }

    /// 理由里说的那一条：编号最高位是 0 的，是这一段代码里记下的第几条关系；是 1 的，是不变式表里的第几条，
    /// 它得正起着作用。作废了的、出了作用域的、别的函数体里的，都不算。
    fn fact(&self, index: u32) -> Option<&Form> {
        if index & HELD == 0 {
            return self.known.get(self.frame.checked_add(index as usize)?).filter(|f| !f.dead).map(|f| &f.form);
        }
        let k = index & !HELD;
        let at = *self.place.get(k as usize)?;
        self.held.get(at).filter(|h| h.k == k && !h.dead && at >= self.held_frame).map(|h| &h.form)
    }

    /// 正式的一遍里，用到了哪几条不变式，记下来。
    fn cite(&self, terms: &[(u32, u64)]) {
        if self.strict {
            terms.iter().filter(|(index, _)| index & HELD != 0).for_each(|(index, _)| self.notes.cite(index & !HELD));
        }
    }

    /// 一条不变式从这里起起作用。
    fn hold(&mut self, k: u32, form: Form) {
        if form.parts.is_empty() {
            return;
        }
        let at = self.held.len();
        self.mention(true, at, &form);
        if let Some(slot) = self.place.get_mut(k as usize) {
            *slot = at;
        }
        self.held.push(Held { k, form, dead: false });
    }

    /// 式子 `f` 是照着 `among` 里某个表达式读出来的，读的是变量现在的值。这几个表达式里面要是给 `f` 提到的变量赋过值，
    /// 算那个表达式的时候它还是赋值以前的值，和现在对不上：这样的式子不能用。
    fn steady(&self, f: &Form, among: &[Expr]) -> bool {
        let mut steady = true;
        if self.program.moving {
            among.iter().for_each(|e| walk::assigned(e, &mut |id| steady &= !f.parts.contains_key(&id)));
        }
        steady
    }

    /// 从第 `from` 条起新记的关系，是照着 `among` 这几个表达式记的。见 [`Run::steady`]：对不上的作废。
    fn unsettle(&mut self, from: usize, among: &[Expr]) {
        if self.program.moving && from < self.known.len() {
            let mut moved = Vec::new();
            among.iter().for_each(|e| walk::assigned(e, &mut |id| moved.push(id)));
            for fact in &mut self.known[from..] {
                fact.dead |= moved.iter().any(|id| fact.form.parts.contains_key(id));
            }
        }
    }

    /// 条件成立（或不成立）时，里面的比较各是一条关系。`&&`、`||`、`!` 的拆法和 [`Run::facts`] 相同。
    fn learn(&mut self, cond: &Expr, truth: bool) {
        match &cond.kind {
            ExprKind::Unary(UnOp::Not, inner) => self.learn(inner, !truth),
            ExprKind::Binary(op @ (BinOp::And | BinOp::Or), a, b) if truth == (*op == BinOp::And) => {
                self.learn(a, truth);
                self.learn(b, truth);
            }
            ExprKind::Binary(op, a, b) => {
                // 成立的是哪一种：左边小（不然是右边小）；带不带等号。整数里 a < b 就是 a + 1 <= b。
                let (left_small, or_equal) = match (op, truth) {
                    (BinOp::Lt, true) | (BinOp::Ge, false) => (true, false),
                    (BinOp::Le, true) | (BinOp::Gt, false) => (true, true),
                    (BinOp::Gt, true) | (BinOp::Le, false) => (false, false),
                    (BinOp::Ge, true) | (BinOp::Lt, false) => (false, true),
                    (BinOp::Eq, true) | (BinOp::Ne, false) => {
                        // 相等：两个方向各一条。
                        let (Some(x), Some(y)) = (proof::form(self.program, a), proof::form(self.program, b)) else { return };
                        let Some(gap) = x.add(&y, -1) else { return };
                        self.note(gap.scaled(1));
                        self.note(gap.scaled(-1));
                        return;
                    }
                    _ => return,
                };
                let (Some(x), Some(y)) = (proof::form(self.program, a), proof::form(self.program, b)) else { return };
                let Some(gap) = x.add(&y, -1) else { return };
                let gap = gap.scaled(if left_small { 1 } else { -1 });
                self.note(gap.and_then(|g| g.moved(if or_equal { 0 } else { 1 })));
            }
            _ => {}
        }
    }

    /// 缓冲区 `id` 现在是空的：刚声明的，或者外面给的、刚进来的。个数不超过 0，也不小于 0。
    /// 两条的先后和前端记的一样——理由里说的是“第几条关系”。
    fn empty(&mut self, id: LocalId) {
        self.note(Some(Form::variable(id)));
        self.note(Form::variable(id).scaled(-1));
    }

    /// `let x = 式子`：x 等于这个式子。式子是对带契约的函数的调用时，记的是契约里对结果的那几条保证。
    /// 可变的变量只在程序写明关系里算上它们的时候才记。
    fn define(&mut self, id: LocalId, init: &Expr) -> R<()> {
        let l = self.local(id)?;
        // 缓冲区一开始是空的（第一层核对过它的右边是 `[]`）：个数 ≤ 0；不小于 0 是它的范围说的。
        if l.is_buffer() {
            self.empty(id);
            return Ok(());
        }
        if l.ty != Ty::Int || (l.mutable && !self.program.moving) {
            return Ok(());
        }
        let x = Form::variable(id);
        if let ExprKind::Invoke(k, args) = &init.kind {
            let contract = self.program.funcs.get(*k as usize).and_then(|f| f.contract.as_ref());
            for rel in contract.iter().flat_map(|c| &c.promises) {
                let fact = self.fill(rel, args, Some(&x)).filter(|f| self.steady(f, args));
                self.note(fact);
            }
        } else if let Some(value) = proof::form(self.program, init) {
            self.note(x.add(&value, -1));
            self.note(value.add(&x, -1));
        }
        Ok(())
    }

    /// 契约里的一条关系，参数换成这一次调用给的式子，结果换成 `result`。
    fn fill(&self, rel: &Rel, args: &[Expr], result: Option<&Form>) -> Option<Form> {
        let mut out = Form::number(i128::from(rel.constant));
        for (i, coef) in &rel.terms {
            let arg = proof::form(self.program, args.get(*i as usize)?)?;
            out = out.add(&arg, i128::from(*coef))?;
        }
        match rel.result {
            0 => Some(out),
            coef => out.add(result?, i128::from(coef)),
        }
    }

    /// 契约里的一条关系里说参数的那一半，参数就是函数自己的变量（从 `start` 起）。
    fn on_params(rel: &Rel, start: LocalId) -> Option<Form> {
        let mut out = Form::number(i128::from(rel.constant));
        for (i, coef) in &rel.terms {
            out = out.add(&Form::variable(start.checked_add(*i)?), i128::from(*coef))?;
        }
        Some(out)
    }

    /// 照 `e` 上说 `what` 的那条理由，`f` 最大是多少。没有这条理由、或者照它算不出数来，是 `None`。
    fn at_most(&self, e: &Expr, what: What, f: Option<&Form>) -> R<Option<i128>> {
        let Some(proof) = self.notes.find(e, what, self.strict) else { return Ok(None) };
        self.by(proof, f)
    }

    fn by(&self, proof: &Proof, f: Option<&Form>) -> R<Option<i128>> {
        let Some(f) = f else { return self.refuse("理由挂在一个不是一次式子的地方", None) };
        match proof::weigh(f, &|index| self.fact(index), proof.mu, &proof.terms) {
            Ok(left) => {
                self.cite(&proof.terms);
                Ok(proof::most(&left, &|id| self.span_now(id)).map(|top| top.div_euclid(i128::from(proof.mu))))
            }
            Err(why) => self.refuse(&why, None),
        }
    }

    /// `e` 上的理由说它不小于多少、不超过多少。哪一头没有理由（或者算不出来），那一头就是 `None`。
    fn said(&self, e: &Expr) -> R<(Option<i128>, Option<i128>)> {
        let (up, down) = (self.notes.find(e, What::Upper, self.strict), self.notes.find(e, What::Lower, self.strict));
        if up.is_none() && down.is_none() {
            return Ok((None, None));
        }
        let f = proof::form(self.program, e);
        let high = match up {
            Some(proof) => self.by(proof, f.as_ref())?,
            None => None,
        };
        // 下界是“相反数的上界”再取一次相反数。
        let low = match down {
            Some(proof) => self.by(proof, f.and_then(|f| f.scaled(-1)).as_ref())?.and_then(i128::checked_neg),
            None => None,
        };
        Ok((low, high))
    }

    /// `f ≤ 0` 有没有被 `e` 上说 `what` 的理由说明。
    fn shown(&self, e: &Expr, what: What, f: Option<&Form>) -> R<bool> {
        Ok(self.notes.on() && self.at_most(e, what, f)?.is_some_and(|top| top <= 0))
    }

    /// 单独走的函数在这里交出一个值：契约里结果和参数之间的每一条保证，在这里都得成立。
    fn kept(&self, e: &Expr, v: &Val) -> R<()> {
        let Some(k) = self.alone else { return Ok(()) };
        let (Some(f), Some(start)) = (self.program.funcs.get(k), self.starts.get(k).copied()) else { return Ok(()) };
        let Some(c) = &f.contract else { return Ok(()) };
        // 不会有值：这条路交不出东西。
        let Val::Int(Span(lo, hi)) = v else { return Ok(()) };
        let value = proof::form(self.program, e);
        for (j, rel) in c.promises.iter().enumerate() {
            let params = Self::on_params(rel, start);
            // 只看范围够不够：参数那一半最大多少，加上结果那一项最大多少。
            let top = params.as_ref().and_then(|f| proof::most(f, &|id| self.span_now(id)));
            let by_span = top.zip(proof::edge(i128::from(rel.result), (*lo, *hi))).and_then(|(a, b)| a.checked_add(b)).is_some_and(|top| top <= 0);
            let whole = params.zip(value.as_ref()).and_then(|(f, value)| f.add(value, i128::from(rel.result)));
            if !self.shown(e, What::Ensures(j as u32), whole.as_ref())? && !by_span {
                self.refuse("函数交出来的数可能不满足它保证的关系", ())?;
            }
        }
        Ok(())
    }

    /// 单独走第 `k` 个函数（它带着契约 `c`）。参数只当作契约里写的那样，别的什么都不假设。
    fn alone(&mut self, k: usize, f: &Function, c: &FnContract) -> R<Once> {
        let Some(start) = self.starts.get(k).copied() else { return Err(format!("没有第 {k} 个函数")) };
        if c.needs.len() != f.params as usize {
            return Err(SHAPE.into());
        }
        let params = start..start.saturating_add(f.params);
        for (id, need) in params.clone().zip(&c.needs) {
            let ty = &self.local(id)?.ty;
            let v = match need {
                // 借来的缓冲区：现在有 0 到最多几个成员，别的什么都不知道。它是可变的变量，里面有什么不记。
                Need::Buffer => Val::Any,
                Need::Any => self.any(ty),
                Need::Within(lo, hi) if *ty == Ty::Int => Val::Int(Span(*lo, *hi)),
                Need::Within(..) => return Err(SHAPE.into()),
                Need::Max(max) => {
                    let mut v = self.any(ty);
                    each_text(&mut v, &mut |t| t.max = t.max.min(*max));
                    v
                }
            };
            // 类型就是 Str 的参数从这里起按“它自己的长度”记账，留到调用的地方再换成那一次给的文字。
            self.bind(id, v)?;
        }
        // 契约里要求的参数之间的关系，函数里是已知的。
        if self.notes.on() {
            for rel in &c.relations {
                self.note(Self::on_params(rel, start));
            }
        }
        if !c.promises.is_empty() {
            (self.alone, self.results) = (Some(k), results(f));
        }
        // 调用自己的函数。次数用完以后交出的那个值也是它可能交出来的：它要守保证，也并进交出来的值里。
        // 函数体里调用自己的那一处不往里走：给的参数照契约核对（深度不小于下限就是在这里看的），交出来的值只知道类型和保证的范围。
        // 这是照“调用了多少层”归纳的：里面那一层守契约的话，这一层核对下来也守。层数有限，是类型那一层核对的（深度每层都在变小）。
        let mut spare = None;
        if let Some(recur) = &f.recur {
            let (v, price) = self.expr(&recur.otherwise)?;
            self.kept(&recur.otherwise, &v)?;
            let mut back = self.any(&f.ret);
            if let (Some(promise), Val::Int(_)) = (&c.ensures, &back) {
                back = Val::Int(Span(promise.lo, promise.hi));
            }
            self.inside = Some((k, Once { flat: price.flat, by_param: vec![0; f.params as usize], out: back }));
            spare = Some(v);
        }
        self.returned.push(Val::Void);
        let (tail, mut bill) = self.block(&f.body)?;
        let early = self.returned.pop().unwrap_or(Val::Void);
        let mut out = join(tail, early)?;
        if let Some(v) = spare {
            out = join(out, v)?;
        }
        let mut by_param: Vec<u128> = params.clone().map(|id| bill.take(id)).collect();
        // 账里不该再有别的变量；万一有，按上限算。
        let left: Vec<LocalId> = bill.by_len.iter().map(|(v, _)| *v).collect();
        self.settle(&left, &mut bill);
        // 交出来的值里只留参数：函数别的变量都不在了。
        forget(&mut out, &|id| !params.contains(&id));
        if let (Some(p), Val::Int(Span(lo, hi))) = (&c.ensures, &out) {
            if *lo < p.lo || *hi > p.hi {
                self.refuse("函数交出来的数可能不在它保证的范围里", ())?;
            }
        }
        // 调用自己的函数：上面是函数体走一遍的账。从外面调用一次，函数体最多走 `calls` 遍（执行的一方数着），每一遍给的文字
        // 都不比参数上写的最长长度长：一遍最坏多少（文字都按最长算）乘上遍数，就是这一次调用的账，和这一次给的文字多长无关。
        let mut flat = bill.flat;
        if let Some(recur) = &f.recur {
            for (per, need) in by_param.iter().zip(&c.needs) {
                let max = if let Need::Max(max) = need { *max } else { self.longest };
                flat = flat.saturating_add(per.saturating_mul(u128::from(max)));
            }
            flat = flat.saturating_mul(u128::from(recur.calls));
            by_param.iter_mut().for_each(|per| *per = 0);
        }
        Ok(Once { flat, by_param, out })
    }

    /// 调用带契约的函数：这一次给的参数要满足它的要求；满足的话，账和交出来的值照它单独走那一遍的结果来。
    fn by_contract(&self, f: &Function, start: LocalId, c: &FnContract, once: &Once, vals: &[Val], (call, args): (&Expr, &[Expr])) -> R<(Val, Bill)> {
        for (v, need) in vals.iter().zip(&c.needs) {
            let ok = match (need, v) {
                (Need::Within(lo, hi), Val::Int(Span(a, b))) => lo <= a && b <= hi,
                (Need::Max(max), v) => {
                    let mut within = true;
                    each_text(&mut v.clone(), &mut |t| within &= t.max <= *max);
                    within
                }
                // 没有要求；或者这里不会有值，这次调用走不到。
                _ => true,
            };
            if !ok {
                self.refuse("调用带契约的函数时，给的参数可能不满足它的要求", ())?;
            }
        }
        // 参数之间的关系：各个参数的范围就够说明的不用理由；不够的，调用的地方要挂着理由。
        for (j, rel) in c.relations.iter().enumerate() {
            let mut top = Some(i128::from(rel.constant));
            for (i, coef) in &rel.terms {
                let span = match vals.get(*i as usize) {
                    Some(Val::Int(Span(lo, hi))) => (*lo, *hi),
                    // 不会有值，说它是什么都行。
                    Some(Val::Void) => (0, 0),
                    _ => (i64::MIN, i64::MAX),
                };
                top = top.zip(proof::edge(i128::from(*coef), span)).and_then(|(a, b)| a.checked_add(b));
            }
            let by_span = top.is_some_and(|top| top <= 0);
            // 借给这一次调用的缓冲区不算“赋过值”：看这条关系的时候，函数还没有开始跑，它还没变长。
            let given = self.fill(rel, args, None).filter(|f| args.iter().all(|a| matches!(a.kind, ExprKind::Lend(_)) || self.steady(f, std::slice::from_ref(a))));
            if !self.shown(call, What::Requires(j as u32), given.as_ref())? && !by_span {
                self.refuse("调用带契约的函数时，给的参数可能不满足它要求的关系", ())?;
            }
        }
        let mut bill = Bill::of(once.flat);
        for (v, c) in vals.iter().zip(&once.by_param) {
            match v {
                // 给的文字是从调用方某个变量里切出来的，账记在那个变量头上；说不出来历的按最长算。
                Val::Str(Text { from: Some(w), .. }) => bill.pay_len(*w, *c),
                Val::Str(Text { from: None, max }) => bill.pay(c.saturating_mul(u128::from(*max))),
                _ => {}
            }
        }
        // 交出来的文字是从某个参数里切出来的：就是从这一次给的那段文字里切出来的，不会比它长。
        let params = start..start.saturating_add(f.params);
        let mut out = once.out.clone();
        each_text(&mut out, &mut |t| {
            let given = t.from.filter(|p| params.contains(p)).and_then(|p| vals.get((p - start) as usize));
            *t = match given {
                Some(Val::Str(g)) => Text { from: g.from, max: t.max.min(g.max) },
                _ => Text { from: None, max: t.max },
            };
        });
        Ok((out, bill))
    }

    /// 探针的参数一开始就有值，最长多少写在参数上；外面给的、往里写的缓冲区一开始总是空的（执行的一方保证）。
    fn params(&mut self) -> R<()> {
        (0..).zip(&self.program.params).try_for_each(|(i, max)| self.bind(i, Val::Str(Text { from: None, max: *max })))?;
        for id in self.program.out_ids() {
            self.bind(id, Val::Any)?;
            if self.notes.on() {
                self.empty(id);
            }
        }
        Ok(())
    }

    /// 预跑完，可变整数各在什么范围里。
    fn spans(&self) -> Vec<Span> {
        let shift = |base: i64, by: u128, sign: i128| i128::from(base) + sign * i128::try_from(by).unwrap_or(1 << 100).min(1 << 100);
        (self.set.iter().zip(&self.pushed))
            .map(|(set, (down, up))| match set {
                None => Span::ANY,
                Some(s) => Span(i64::try_from(shift(s.0, *down, -1)).unwrap_or(i64::MIN), i64::try_from(shift(s.1, *up, 1)).unwrap_or(i64::MAX)),
            })
            .collect()
    }

    fn refuse<T>(&self, msg: &str, otherwise: T) -> R<T> {
        if self.strict {
            Err(msg.into())
        } else {
            Ok(otherwise)
        }
    }

    /// 只知道类型时，一个值最多是什么样。
    fn any(&self, ty: &Ty) -> Val {
        let text = Text { from: None, max: self.longest };
        match ty {
            Ty::Never => Val::Void,
            Ty::Int => Val::Int(Span::ANY),
            Ty::Str => Val::Str(text),
            Ty::Option(t) => Val::Opt(Box::new(self.any(t))),
            Ty::Result(t, e) => Val::Res(Box::new(self.any(t)), Box::new(self.any(e))),
            Ty::Tuple(items) => Val::Tup(items.iter().map(|t| self.any(t)).collect()),
            Ty::Seq(item) => {
                let (max, text) = match **item {
                    Ty::Listener => (MAX_LISTENERS, None),
                    Ty::Proc => (MAX_PROCS, None),
                    Ty::Tuple(_) => (MAX_FILES, Some(text)),
                    // 别的都是从文字里切出来的。
                    _ => (self.longest.saturating_add(1), Some(text)),
                };
                Val::Seq(Box::new(self.any(item)), max, text)
            }
            Ty::Array(item, max) => Val::Arr(Box::new(self.any(item)), Span(0, i64::from(*max))),
            Ty::Def(d) => Val::Form(d.variants().iter().map(|v| v.fields.iter().map(|t| self.any(t)).collect()).collect()),
            Ty::Bool | Ty::Unit | Ty::Finding | Ty::Outcome | Ty::Change | Ty::FsError | Ty::Listener | Ty::Proc | Ty::Param(_) => Val::Any,
            // 从缓冲区里取出来的字节：放进去的时候每一处都核对过在 0 到 255 里。
            Ty::Byte => Val::Int(Span(0, 255)),
        }
    }

    fn local(&self, id: LocalId) -> R<&'a wye_core::ir::Local> {
        self.program.locals.get(id as usize).ok_or_else(|| format!("没有变量 ${id}"))
    }

    /// 变量拿到一个值。
    fn bind(&mut self, id: LocalId, v: Val) -> R<()> {
        let (i, l) = (id as usize, self.local(id)?);
        self.here[i] = true;
        self.scope.push(id);
        if l.mutable {
            self.put(i, &v);
            return Ok(());
        }
        self.vals[i] = Some(match v {
            // 一段说不出来历的文字：从这里起，按“这个变量的长度”记账。
            Val::Str(Text { from: None, max }) => {
                self.len[i] = max;
                self.sources.push(id);
                Val::Str(Text { from: Some(id), max })
            }
            v => v,
        });
        Ok(())
    }

    /// 可变变量被直接赋了一个值。只有整数要记。
    fn put(&mut self, i: usize, v: &Val) {
        if let Val::Int(s) = v {
            self.set[i] = Some(self.set[i].map_or(*s, |old| old.hull(*s)));
        }
    }

    fn pat(&mut self, p: &Pat, v: &Val) -> R<()> {
        match (p, v) {
            (Pat::Bind(id), v) => self.bind(*id, v.clone()),
            (Pat::Variant(_, subs) | Pat::Tuple(subs), Val::Void) => subs.iter().try_for_each(|s| self.pat(s, &Val::Void)),
            (Pat::Variant(Variant::Some, subs), Val::Opt(x)) | (Pat::Variant(Variant::Ok, subs), Val::Res(x, _)) | (Pat::Variant(Variant::Err, subs), Val::Res(_, x)) => subs.iter().try_for_each(|s| self.pat(s, x)),
            // 自己定义的类型的第 k 种情况：各个成员对各自的那一个。
            (Pat::Variant(Variant::Of(k), subs), Val::Form(forms)) => match forms.get(*k as usize) {
                Some(items) if items.len() == subs.len() => subs.iter().zip(items).try_for_each(|(s, i)| self.pat(s, i)),
                _ => Err(SHAPE.into()),
            },
            (Pat::Variant(_, subs), _) if subs.is_empty() => Ok(()),
            (Pat::Tuple(subs), Val::Tup(items)) if subs.len() == items.len() => subs.iter().zip(items).try_for_each(|(s, i)| self.pat(s, i)),
            (Pat::Tuple(subs), Val::Any) if subs.is_empty() => Ok(()),
            // “多选一”里没有变量。
            (Pat::Wild | Pat::Int(_) | Pat::Str(_) | Pat::Bool(_) | Pat::Or(_), _) => Ok(()),
            _ => Err(SHAPE.into()),
        }
    }

    /// 这些变量的长度换成各自的上限，并进固定的部分。
    fn settle(&self, gone: &[LocalId], bill: &mut Bill) {
        for v in gone {
            let c = bill.take(*v);
            bill.pay(c.saturating_mul(u128::from(self.len[*v as usize])));
        }
    }

    /// 从第 `mark` 个起的来源出了作用域。
    fn leave(&mut self, mark: usize, bills: [&mut Bill; 2], v: &mut Val) {
        let gone = self.sources.split_off(mark);
        for b in bills {
            self.settle(&gone, b);
        }
        forget(v, &|id| gone.contains(&id));
    }

    /// 把这几段文字扫一遍。
    fn scan(texts: &[Text]) -> Bill {
        let mut bill = Bill::of(if texts.is_empty() { 0 } else { ROUND_UP });
        for t in texts {
            match t.from {
                Some(v) => bill.pay_len(v, 1),
                None => bill.pay(u128::from(t.max)),
            }
        }
        bill
    }

    fn block(&mut self, b: &Block) -> R<(Val, Bill)> {
        let (mark, undo) = (self.sources.len(), self.mark());
        let mut bill = Bill::default();
        for s in &b.stmts {
            bill.pay(STEP);
            bill.add(self.stmt(s)?);
            // `if 条件 { 离开 }` 之后：条件一定不成立。
            if let Stmt::Expr(Expr { kind: ExprKind::If(cond, Block { ty: Ty::Never, .. }, None), .. }) = s {
                self.assume(cond, false);
            }
        }
        let mut val = match &b.tail {
            Some(e) => {
                let (v, c) = self.expr(e)?;
                bill.add(c);
                v
            }
            None if b.ty == Ty::Never => Val::Void,
            None => Val::Any,
        };
        self.restore(undo);
        self.leave(mark, [&mut bill, &mut Bill::default()], &mut val);
        Ok((val, bill))
    }

    /// 不含语句自己的那一步。
    fn stmt(&mut self, s: &Stmt) -> R<Bill> {
        match s {
            Stmt::Let { pat, init, else_ } => {
                let (v, mut bill) = self.expr(init)?;
                bill.pay(pat_cost(pat));
                if let Some(b) = else_ {
                    // 对不上才走这一段，走了就离开：后面的代码看到的是没走它的样子。
                    let mut fork = self.fork();
                    bill.add(self.block(b)?.1);
                    self.arm(&mut fork, b.ty == Ty::Never);
                    fork.live += 1;
                    self.join(fork);
                }
                self.pat(pat, &v)?;
                if let (true, Pat::Bind(id), None) = (self.notes.on(), pat, else_) {
                    self.define(*id, init)?;
                }
                Ok(bill)
            }
            Stmt::For { pat, iter, body, .. } => self.for_(pat, iter, body),
            Stmt::Assign { local, value } => self.assign(*local, value),
            Stmt::Push { local, value } => self.push(*local, value),
            Stmt::Put { local, index, value } => self.replace(*local, index, value),
            Stmt::Expr(e) => Ok(self.expr(e)?.1),
        }
    }

    /// `xs.push(值);`：先算值，再看放不放得下——个数 − (最多几个 − 1) ≤ 0。个数的范围一直是 0 到最多几个，
    /// 光看范围从来看不出来：每一处都得有理由，挂在那个值上。放进去以后个数多了 1：对不变式来说就是一句 `个数 += 1`
    /// （[`Run::keep`]、[`Run::changed`]）；记下的关系不作废，跟着挪一下（[`Run::grow`]）。放进去的是什么不记。
    fn push(&mut self, id: LocalId, value: &Expr) -> R<Bill> {
        let (v, bill) = self.expr(value)?;
        let Some((item, max)) = self.program.buffer(id) else { return Err(SHAPE.into()) };
        self.fits(item, &v)?;
        let room = Form::variable(id).moved(1 - i128::from(max));
        if !self.shown(value, What::Room, room.as_ref())? {
            self.refuse("往缓冲区里加的时候，看不出它还没满", ())?;
        }
        let one = Expr { ty: Ty::Int, kind: ExprKind::Int(1), at: value.at };
        let kept = self.keep(id, value, Some((&one, false)))?;
        self.changed(id, value, Some((Span(1, 1), false)), &kept);
        // 核对过的那几条不变式：个数一变把它们作废了，现在重新起作用。
        for (k, form) in kept {
            self.revive(k, form);
        }
        Ok(bill)
    }

    /// 往成员是字节的缓冲区里放的数，得从范围就看得出来在 0 到 255 里。
    fn fits(&self, item: &Ty, v: &Val) -> R<()> {
        if *item == Ty::Byte {
            let Span(lo, hi) = int(v)?;
            if lo < 0 || hi > 255 {
                return self.refuse("往字节的缓冲区里放的数可能不在 0 到 255 里", ());
            }
        }
        Ok(())
    }

    /// `xs[下标] = 值;`：先算下标，再算值，然后看下标是不是比缓冲区现在的个数小——下标 − 个数 + 1 ≤ 0，
    /// 得有理由，挂在那个值上。个数没有变，记下的关系都照旧。
    fn replace(&mut self, id: LocalId, index: &Expr, value: &Expr) -> R<Bill> {
        let (i, mut bill) = self.expr(index)?;
        if int(&i)?.0 < 0 {
            self.refuse("下标可能是负数", ())?;
        }
        let (v, c) = self.expr(value)?;
        bill.add(c);
        let Some((item, _)) = self.program.buffer(id) else { return Err(SHAPE.into()) };
        self.fits(item, &v)?;
        // 下标的式子读的是变量现在的值：算那个值的时候要是给它里面的变量赋过值，就和刚才算出来的下标对不上了。
        let f = proof::form(self.program, index).filter(|f| self.steady(f, std::slice::from_ref(value))).and_then(|f| f.add(&Form::variable(id), -1)).and_then(|f| f.moved(1));
        if !self.shown(value, What::Place, f.as_ref())? {
            self.refuse("要改的下标可能超出缓冲区现在的长度", ())?;
        }
        Ok(bill)
    }

    fn assign(&mut self, id: LocalId, value: &Expr) -> R<Bill> {
        let i = id as usize;
        // `x = x + d`、`x = d + x`、`x = x - d`：累加。`d` 是哪个表达式，是加还是减。
        let step = match &value.kind {
            ExprKind::Binary(op @ (BinOp::Add | BinOp::Sub), a, b) => {
                let itself = |e: &Expr| matches!(e.kind, ExprKind::Local(v) if v == id);
                match op {
                    _ if itself(a) => Some((&**b, *op == BinOp::Sub)),
                    BinOp::Add if itself(b) => Some((&**a, false)),
                    _ => None,
                }
            }
            _ => None,
        };
        // 预跑时，累加不算“赋了一个新值”：记下它最多能把 x 推多远——这一句最多执行几次 × d 最大多少。
        if let (false, Some((by, minus))) = (self.strict, step) {
            let (v, bill) = self.expr(by)?;
            let Span(lo, hi) = int(&v)?;
            let (mut down, mut up) = (u128::from(lo.min(0).unsigned_abs()), u128::from(hi.max(0).unsigned_abs()));
            if minus {
                std::mem::swap(&mut down, &mut up);
            }
            let p = &mut self.pushed[i];
            p.0 = p.0.saturating_add(down.saturating_mul(self.times));
            p.1 = p.1.saturating_add(up.saturating_mul(self.times));
            self.changed(id, value, Some((Span(lo, hi), minus)), &[]);
            return Ok(bill);
        }
        // 正式的一遍照常把整个式子算一遍（账不变）；`d` 在什么范围里，算到它的时候顺手记下。
        let watch = std::mem::replace(&mut self.watch, step.map(|(by, _)| std::ptr::from_ref(by)));
        let done = self.expr(value);
        self.watch = watch;
        let (v, bill) = done?;
        let by = step.and_then(|(_, minus)| Some((self.caught.take()?, minus)));
        let kept = self.keep(id, value, step)?;
        self.put(i, &v);
        self.changed(id, value, by, &kept);
        // 核对过的那几条：赋值把它们作废了，现在重新起作用。
        for (k, form) in kept {
            self.revive(k, form);
        }
        Ok(bill)
    }

    /// 这一句赋值的右边挂着的“第几条不变式过了这一句还成立”，各自核对：不变式里这个变量换成新的值（累加的是旧值加上
    /// 那个数，直接赋的就是右边），照理由从赋值以前还算数的关系里加出来，不超过 0 才算。只在正式的一遍做。
    /// 那条不变式自己这时候不必还算数（前面别的赋值也许已经把它作废了）：这一句在它的循环里就行，
    /// 核对的是“这一句以后成立”，用不着它以前成立。出了循环还起着作用的，也可以这样接着往下带。
    /// 给出成立的那几条（表里的第几条，式子）：赋值以后它们接着起作用，这一句也不算进它们“转一圈变了多少”。
    fn keep(&self, id: LocalId, value: &Expr, step: Option<(&Expr, bool)>) -> R<Vec<(u32, Form)>> {
        let mut kept = Vec::new();
        if !self.strict {
            return Ok(kept);
        }
        for at in self.notes.kept_on(value) {
            let Some(proof) = self.notes.proof(at) else { continue };
            let What::Kept(k) = proof.what else { continue };
            // 这一句得在那条不变式的循环里（或者它出了循环还起着作用），而且它提到了这个变量。
            let rings = self.loops[self.loops_frame..].iter().rev();
            let form = rings.flat_map(|ring| &ring.entered).find(|(n, _)| *n == k).map(|(_, f)| f).or_else(|| self.fact(HELD | k));
            let Some((form, c)) = form.and_then(|f| Some((f, *f.parts.get(&id)?))) else {
                return Err("有一条理由说一条不变式过了赋值还成立，可这一句不在那条不变式的循环里，或者它说的不是这个变量".into());
            };
            let after = match step {
                Some((by, minus)) => proof::form(self.program, by).and_then(|d| form.add(&d, if minus { -c } else { c })),
                None => proof::form(self.program, value).and_then(|now| form.add(&Form::variable(id), -c)?.add(&now, c)),
            };
            let Some(after) = after else { return Err("有一条理由说一条不变式过了赋值还成立，可赋的值不是一次式子".into()) };
            let left = proof::weigh(&after, &|index| self.fact(index), proof.mu, &proof.terms)?;
            // 用到了哪几条不变式。它自己不算：一条不变式不能只靠“自己守得住自己”就算用上了。
            proof.terms.iter().filter(|(index, _)| index & HELD != 0 && index & !HELD != k).for_each(|(index, _)| self.notes.cite(index & !HELD));
            if proof::most(&left, &|id| self.span_now(id)).is_none_or(|top| top.div_euclid(i128::from(proof.mu)) > 0) {
                return Err("不变式过了这一句赋值不一定还成立".into());
            }
            kept.push((k, form.clone()));
        }
        Ok(kept)
    }

    /// 变量 `id` 被赋了值。`by` 是累加的那个数的范围、是不是减；不是累加就是 `None`。
    /// 只有程序写明关系里算上可变变量的时候才有事可做：外面各层循环记下它这一圈变了多少；提到它的关系作废；
    /// 直接赋的值要是个一次式子（里面没有它自己），它从这里起就等于那个式子。
    /// `kept` 是过了这一句还成立的那几条不变式（见 [`Run::keep`]）：这一句另外记在它们名下。
    fn changed(&mut self, id: LocalId, value: &Expr, by: Option<(Span, bool)>, kept: &[(u32, Form)]) {
        if !self.program.moving {
            return;
        }
        let by = by.map(|(Span(lo, hi), minus)| if minus { (-i128::from(hi), -i128::from(lo)) } else { (i128::from(lo), i128::from(hi)) });
        // 从里往外：这一句在里面那层循环的一圈里最多执行 1 次，在外面一层的一圈里最多执行“里面那层的圈数”次。
        let mut times: u128 = 1;
        for ring in self.loops[self.loops_frame..].iter_mut().rev() {
            let most = i128::try_from(times).unwrap_or(i128::MAX);
            ring.moved.entry(id).or_default().more(by, most);
            for (k, _) in kept {
                ring.spared.entry((*k, id)).or_default().more(by, most);
            }
            times = times.saturating_mul(ring.rounds);
        }
        // 缓冲区多了一个成员：记下的关系不作废，跟着挪。
        if self.program.buffer(id).is_some() {
            self.grow(id);
        } else {
            self.forget(id);
        }
        if by.is_none() && self.notes.on() && self.program.locals.get(id as usize).is_some_and(|l| l.ty == Ty::Int) {
            if let Some(now) = proof::form(self.program, value).filter(|f| !f.parts.contains_key(&id)) {
                let x = Form::variable(id);
                self.note(x.add(&now, -1));
                self.note(now.add(&x, -1));
            }
        }
    }

    /// 进循环：挂在这个循环上的不变式，各自核对“进循环时成立”——循环变量换成开头，照它带的理由把已知的关系加起来。
    /// 要在“循环体里会被赋值的变量”的关系作废之前做。给出（表里的第几条，式子）。只在正式的一遍做。
    fn enter(&mut self, at: &Expr, var: Option<LocalId>, first: Option<&Form>) -> R<Vec<(u32, Form)>> {
        let mut entered = Vec::new();
        if !self.strict {
            return Ok(entered);
        }
        for k in self.notes.held_on(at) {
            let Some(inv) = self.notes.invariant(k) else { continue };
            let mut form = Form::number(i128::from(inv.constant));
            for (id, c) in &inv.terms {
                // 说的只能是进循环时看得见的变量（它们在循环里要么不变，要么是计数器），和这个循环自己的循环变量。
                if Some(*id) != var && !self.here.get(*id as usize).copied().unwrap_or(false) {
                    return Err("不变式里有一个进循环时还看不见的变量".into());
                }
                form.parts.insert(*id, i128::from(*c));
            }
            let coef = var.and_then(|i| form.parts.get(&i).copied()).unwrap_or(0);
            let start = match (coef, var) {
                (0, _) => Some(form.clone()),
                (_, Some(i)) => first.and_then(|first| form.add(&Form::variable(i), -coef)?.add(first, coef)),
                _ => None,
            };
            let Some(start) = start else { return Err("不变式里有循环变量，可循环的开头不是一次式子".into()) };
            let left = proof::weigh(&start, &|index| self.fact(index), inv.mu, &inv.by)?;
            self.cite(&inv.by);
            if proof::most(&left, &|id| self.span_now(id)).is_none_or(|top| top.div_euclid(i128::from(inv.mu)) > 0) {
                return Err("不变式进循环的时候不一定成立".into());
            }
            entered.push((k as u32, form));
        }
        Ok(entered)
    }

    /// 出了循环：带进去的不变式，各自核对“转一圈以后还成立”——循环变量加了 1，每个变量这一圈最多变多少取最不利的，
    /// 式子没有变大。有理由说明“过了那一句这条不变式还成立”的赋值不算在里面：那一句以后式子不超过 0，
    /// 从那里往后还是只会再变大“别的赋值加起来”那么多。
    /// 成立的留下出了循环以后的样子：没有循环变量的原样；有的，循环变量换成结尾（`end` 给了才行）。
    fn after(&mut self, entered: Vec<(u32, Form)>, turned: Option<Loop>, var: Option<LocalId>, end: Option<&Form>) -> R<()> {
        let Some(turned) = turned else { return Ok(()) };
        for (k, form) in entered {
            let coef = var.and_then(|i| form.parts.get(&i).copied()).unwrap_or(0);
            let mut grows = Some(coef);
            for (id, c) in form.parts.iter().filter(|(id, _)| Some(**id) != var) {
                let Some(drift) = turned.moved.get(id) else { continue };
                let worst = drift.worst(turned.spared.get(&(k, *id)).copied().unwrap_or_default(), *c);
                grows = grows.zip(worst).and_then(|(sum, worst)| sum.checked_add(worst));
            }
            if grows.is_none_or(|grows| grows > 0) {
                return Err("不变式转一圈以后不一定还成立".into());
            }
            let out = match (coef, var) {
                (0, _) => Some(form),
                (_, Some(i)) => end.and_then(|end| form.add(&Form::variable(i), -coef)?.add(end, coef)),
                _ => None,
            };
            if let Some(out) = out {
                self.hold(k, out);
            }
        }
        Ok(())
    }

    fn for_(&mut self, pat: &Pat, iter: &Iter, body: &Block) -> R<Bill> {
        let (mark, undo) = (self.sources.len(), self.mark());
        // 循环体里会被赋值的变量：进了循环，提到它们的关系就不算数了（上一圈可能改过）。
        let mut touched: Vec<LocalId> = Vec::new();
        if self.program.moving {
            walk::assigned_in(body, &mut |id| touched.push(id));
        }
        let still = |f: &Form| !touched.iter().any(|id| f.parts.contains_key(id));
        // 带进循环的不变式；循环变量（`for i in a..b` 的 i）；出了循环能用来换掉循环变量的那个结尾。
        let entered;
        let (mut var, mut last) = (None, None);
        // 最多几圈；切的是哪段文字；循环变量如果就是切出来的那一段，是谁。
        let (mut bill, rounds, whole, piece) = match iter {
            Iter::Range(lo, hi) => {
                let (l, mut bill) = self.expr(lo)?;
                let (h, c) = self.expr(hi)?;
                bill.add(c);
                let (Span(from, low), Span(high, to)) = (int(&l)?, int(&h)?);
                let mut rounds = (from != i64::MIN && to != i64::MAX).then(|| (i128::from(to) - i128::from(from)).max(0) as u128);
                let (first, end) = if self.notes.on() { (proof::form(self.program, lo), proof::form(self.program, hi)) } else { (None, None) };
                if self.notes.on() {
                    // 理由说的是两头相差多少：转的圈数不会比它多。
                    let apart = end.as_ref().zip(first.as_ref()).and_then(|(end, first)| end.add(first, -1));
                    if let Some(top) = self.at_most(hi, What::Span, apart.as_ref())? {
                        let said = top.max(0) as u128;
                        rounds = Some(rounds.map_or(said, |r| r.min(said)));
                    }
                }
                let rounds = match rounds {
                    Some(rounds) => rounds,
                    None => self.refuse("循环的圈数没有上界", u128::MAX)?,
                };
                // 开头的式子读的是变量现在的值：算结尾的时候要是给它里面的变量赋过值，就和循环真正的开头对不上了。
                let first = first.filter(|f| self.steady(f, std::slice::from_ref(hi)));
                if let Pat::Bind(id) = pat {
                    let l = self.local(*id)?;
                    var = (!l.mutable && l.ty == Ty::Int).then_some(*id);
                }
                entered = self.enter(hi, var, first.as_ref())?;
                touched.iter().for_each(|id| self.forget(*id));
                self.pat(pat, &Val::Int(Span(from, to.saturating_sub(1).max(from))))?;
                // 循环变量不小于开头，比结尾小。开头、结尾里要是有循环体里会变的变量，这两条就说不成。
                if let Some(id) = var {
                    let i = Form::variable(id);
                    self.note(first.filter(still).and_then(|first| first.add(&i, -1)));
                    self.note(end.clone().filter(still).and_then(|end| i.add(&end, -1)).and_then(|f| f.moved(1)));
                }
                // 出了循环，循环变量可以换成结尾：要看得出开头不比结尾大（不然一圈都没转，说的还是开头）。
                last = end.filter(|end| low <= high && still(end));
                (bill, rounds, None, None)
            }
            Iter::Each(seq) => {
                let (v, mut bill) = self.expr(seq)?;
                entered = self.enter(seq, None, None)?;
                touched.iter().for_each(|id| self.forget(*id));
                let (item, max, whole) = match v {
                    Val::Seq(item, max, whole) => (*item, max, whole),
                    // 数组：有几个成员转几圈。成员早就切好了，不用再扫。
                    Val::Arr(item, Span(_, most)) => (*item, most.max(0) as u64, None),
                    Val::Void => (Val::Void, 0, None),
                    _ => return Err(SHAPE.into()),
                };
                // 直接写 `t.lines()`、`t.split(…)` 时，切的这一遍调用时收过了；遍历一个存起来的值，要重新切一遍。
                if let (Some(t), false) = (whole, matches!(seq.kind, ExprKind::Call(Func::StrLines | Func::StrSplit, _))) {
                    bill.add(Self::scan(&[t]));
                }
                let piece = match (pat, &item, whole) {
                    (Pat::Bind(id), Val::Str(t), Some(_)) if !self.local(*id)?.mutable => {
                        self.len[*id as usize] = t.max;
                        self.vals[*id as usize] = Some(Val::Str(Text { from: Some(*id), max: t.max }));
                        Some(*id)
                    }
                    // 目录下的一个文件：内容放在哪个变量里，就按哪个变量的长度记账。
                    (Pat::Bind(id), Val::Tup(_), Some(_)) => Some(self.file(pat, *id, item)?),
                    (Pat::Tuple(subs), Val::Tup(_), Some(_)) => match subs.as_slice() {
                        [_, Pat::Bind(id)] => Some(self.file(pat, *id, item)?),
                        _ => {
                            self.pat(pat, &item)?;
                            None
                        }
                    },
                    _ => {
                        self.pat(pat, &item)?;
                        None
                    }
                };
                (bill, u128::from(max), whole, piece)
            }
        };
        let outer = self.times;
        self.times = outer.saturating_mul(rounds);
        if self.program.moving {
            self.loops.push(Loop { rounds, moved: BTreeMap::new(), spared: BTreeMap::new(), entered: entered.clone() });
        }
        let (from, limit) = (self.flips.len(), self.held.len());
        for (k, form) in &entered {
            self.hold(*k, form.clone());
        }
        let round = self.block(body);
        self.times = outer;
        let turned = if self.program.moving { self.loops.pop() } else { None };
        self.restore(undo);
        // 外面的不变式在循环体里重新起过作用的：循环也许一圈没转，出来不算数。
        self.shut(from, limit);
        let mut round = round?.1;
        self.after(entered, turned, var, last.as_ref())?;
        // 函数在循环里 `return` 出去的那一段，出了循环记在整段文字名下。
        if let (Some(piece), Some(seen)) = (piece, self.returned.last_mut()) {
            adopt(seen, piece, whole.and_then(|t| t.from));
        }
        round.pay(STEP + pat_cost(pat));
        self.leave(mark, [&mut round, &mut Bill::default()], &mut Val::Any);
        // 按“这一段的长度”记的账：各圈的长度加起来不超过整段文字。
        let per_byte = piece.map_or(0, |v| round.take(v));

        match whole.and_then(|t| t.from.map(|v| (v, t))) {
            // 圈数不超过 len(v) + 1：固定的部分、别的变量的部分都乘上它；两个长度相乘时，把其中一个换成上限。
            Some((v, _)) => {
                let mut on_v = round.flat.saturating_add(per_byte);
                for (w, c) in &round.by_len {
                    on_v = on_v.saturating_add(c.saturating_mul(u128::from(self.len[*w as usize])));
                }
                bill.add(round);
                bill.pay_len(v, on_v);
            }
            None => {
                bill.pay(round.flat.saturating_mul(rounds));
                if rounds > 0 {
                    round.by_len.iter().for_each(|(w, c)| bill.pay_len(*w, c.saturating_mul(rounds)));
                }
                bill.pay(per_byte.saturating_mul(whole.map_or(0, |t| u128::from(t.max))));
            }
        }
        Ok(bill)
    }

    /// 循环变量拿到目录下的一个文件（名字，内容）。内容的长度从这里起记在变量 `id` 名下；给出 `id`。
    fn file(&mut self, pat: &Pat, id: LocalId, item: Val) -> R<LocalId> {
        let Val::Tup(mut parts) = item else { return Err(SHAPE.into()) };
        let Some(Val::Res(ok, _)) = parts.last_mut() else { return Err(SHAPE.into()) };
        match &mut **ok {
            Val::Str(t) => {
                self.local(id)?;
                self.len[id as usize] = t.max;
                t.from = Some(id);
            }
            Val::Void => {}
            _ => return Err(SHAPE.into()),
        }
        self.pat(pat, &Val::Tup(parts))?;
        Ok(id)
    }

    /// `a[i]` 不会越界：`i` 不是负数，而且比数组的成员少。
    /// `e` 是整个式子，说“比成员的个数小”的理由挂在它上面；`i`、`len` 是下标和成员个数的范围。
    /// `array` 里放的是文字的话，取的是字节，`len` 是它有多少字节（`what` 是报错里怎么叫它）。
    fn within(&self, e: &Expr, array: LocalId, index: &Expr, i: Span, len: Span, what: &str) -> R<()> {
        if i.0 < 0 {
            self.refuse("下标可能是负数", ())?;
        }
        // 只看范围够不够：下标最大的时候，也比成员最少的时候小。
        let by_span = i.1 < len.0;
        // 不够的要有理由：下标 − 成员的个数 + 1 ≤ 0。
        let f = proof::form(self.program, index).and_then(|f| f.add(&Form::variable(array), -1)).and_then(|f| f.moved(1));
        if !self.shown(e, What::Index, f.as_ref())? && !by_span {
            self.refuse(&format!("下标可能超出{what}的长度"), ())?;
        }
        Ok(())
    }

    fn all(&mut self, items: &[Expr]) -> R<(Vec<Val>, Bill)> {
        let (mut vals, mut bill) = (Vec::new(), Bill::default());
        for e in items {
            let (v, c) = self.expr(e)?;
            vals.push(v);
            bill.add(c);
        }
        Ok((vals, bill))
    }

    /// 造一个变体的值。
    #[inline(never)]
    fn make(&mut self, v: Variant, args: &[Expr], ty: &Ty) -> R<(Val, Bill)> {
        let (mut vals, bill) = self.all(args)?;
        let mut one = || Box::new(vals.pop().unwrap_or(Val::Void));
        let val = match (v, ty) {
            (Variant::Some | Variant::None, _) => Val::Opt(one()),
            (Variant::Ok, _) => Val::Res(one(), Box::new(Val::Void)),
            (Variant::Err, _) => Val::Res(Box::new(Val::Void), one()),
            (Variant::FsNotFound | Variant::FsDenied | Variant::FsTooBig | Variant::FsNotFile | Variant::FsOther, _) => Val::Any,
            // 自己定义的类型：这一种情况的成员就是给的这几个，别的情况里没有值。
            (Variant::Of(k), Ty::Def(def)) => made(def, k, vals)?,
            (Variant::Of(_), _) => return Err(SHAPE.into()),
        };
        Ok((val, bill))
    }

    /// 取一个成员。
    #[inline(never)]
    fn field(&mut self, inner: &Expr, f: Field) -> R<(Val, Bill)> {
        let (from, bill) = self.expr(inner)?;
        let val = match (f, from) {
            (Field::ListenerPort, _) => Val::Int(Span(0, MAX_PORT)),
            (Field::ProcPid, _) => Val::Int(Span(0, MAX_PID)),
            (Field::ListenerProcess | Field::ProcName, _) => Val::Str(Text { from: None, max: MAX_NAME }),
            // 自己定义的 struct 的第几个成员：造它的时候放进去的是什么样，取出来就是什么样。
            (Field::Part(_), Val::Void) => Val::Void,
            (Field::Part(i), Val::Form(mut forms)) if forms.len() == 1 && (i as usize) < forms[0].len() => forms.swap_remove(0).swap_remove(i as usize),
            (Field::Part(_), _) => return Err(SHAPE.into()),
        };
        Ok((val, bill))
    }

    fn expr(&mut self, e: &Expr) -> R<(Val, Bill)> {
        // 这个式子上挂着的理由说的范围。加减乘算完以后，先和它取重叠，再看装不装得下。
        let said = if self.notes.on() && e.ty == Ty::Int { self.said(e)? } else { (None, None) };
        let (mut val, mut bill) = match &e.kind {
            ExprKind::Int(n) => (Val::Int(Span(*n, *n)), Bill::default()),
            ExprKind::Str(s) => (Val::Str(Text { from: None, max: s.len() as u64 }), Bill::default()),
            ExprKind::Bool(_) => (Val::Any, Bill::default()),
            ExprKind::Break | ExprKind::Continue => (Val::Void, Bill::default()),
            // 借出去的缓冲区：不是值。它变长了多少，在调用那里记（[`Run::lent`]）。
            ExprKind::Lend(_) => (Val::Any, Bill::default()),
            ExprKind::Local(id) => {
                let l = self.local(*id)?;
                let v = match &self.vals[*id as usize] {
                    // 可变的变量随时会被改：整数用预跑得到的范围，别的只按类型说。
                    _ if l.mutable && l.ty == Ty::Int => Val::Int(self.spans[*id as usize]),
                    Some(v) if !l.mutable => v.clone(),
                    _ => self.any(&l.ty),
                };
                (v, Bill::default())
            }
            ExprKind::Call(f, args) => self.call(*f, args)?,
            ExprKind::Invoke(k, args) => self.invoke(*k, args, e)?,
            // 这两样各是一个单独的函数：`expr` 一层套一层地走，它自己的栈帧越小越好。
            ExprKind::Make(v, args) => self.make(*v, args, &e.ty)?,
            ExprKind::Field(inner, f) => self.field(inner, *f)?,
            ExprKind::Unary(op, inner) => {
                let (v, bill) = self.expr(inner)?;
                let val = match op {
                    UnOp::Not => Val::Any,
                    UnOp::Neg => {
                        let Span(lo, hi) = int(&v)?;
                        Val::Int(self.fit(narrow((-i128::from(hi), -i128::from(lo)), said))?)
                    }
                };
                (val, bill)
            }
            ExprKind::Binary(op @ (BinOp::And | BinOp::Or), a, b) => {
                // 解释器只在左边是真（`&&`）或假（`||`）的时候才算右边：核对右边的时候，左边说的算已知的。
                let (_, mut bill) = self.expr(a)?;
                let undo = self.mark();
                // 右边走了或者没走：和没有 else 的 if 一样对。
                let mut fork = self.fork();
                self.assume(a, *op == BinOp::And);
                let (_, c) = self.expr(b)?;
                self.restore(undo);
                self.arm(&mut fork, b.ty == Ty::Never);
                fork.live += 1;
                self.join(fork);
                bill.add(c);
                (Val::Any, bill)
            }
            ExprKind::Binary(op, a, b) => {
                let (x, mut bill) = self.expr(a)?;
                let (y, c) = self.expr(b)?;
                bill.add(c);
                let val = match op {
                    BinOp::Eq | BinOp::Ne => {
                        // 比两段文字，要把它们扫一遍。
                        if let (Val::Str(s), Val::Str(t)) = (&x, &y) {
                            bill.add(Self::scan(&[*s, *t]));
                        }
                        Val::Any
                    }
                    BinOp::Or | BinOp::And | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => Val::Any,
                    BinOp::BitOr | BinOp::BitAnd | BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => Val::Int(self.arith(*op, int(&x)?, int(&y)?, said)?),
                };
                (val, bill)
            }
            ExprKind::Tuple(items) => {
                let (vals, bill) = self.all(items)?;
                (if vals.is_empty() { Val::Any } else { Val::Tup(vals) }, bill)
            }
            ExprKind::Array(items) => {
                let (vals, bill) = self.all(items)?;
                let count = vals.len() as i64;
                let mut item = Val::Void;
                for v in vals {
                    item = join(item, v)?;
                }
                (Val::Arr(Box::new(item), Span(count, count)), bill)
            }
            ExprKind::Index(id, index) => {
                let (i, bill) = self.expr(index)?;
                let l = self.local(*id)?;
                let val = match &self.vals[*id as usize] {
                    // 缓冲区：放进去的是什么不记，取出来的只按类型说；现在有几个只知道在 0 到最多几个之间，每一处都得有理由。
                    _ if l.is_buffer() => {
                        let Ty::Array(item, max) = &l.ty else { return Err(SHAPE.into()) };
                        self.within(e, *id, index, int(&i)?, Span(0, i64::from(*max)), "缓冲区")?;
                        self.any(item)
                    }
                    Some(Val::Arr(item, len)) if !l.mutable => {
                        let (item, len) = ((**item).clone(), *len);
                        self.within(e, *id, index, int(&i)?, len, "数组")?;
                        item
                    }
                    // 文字的第几个字节（S22）。文字可以是空的：光看范围从来不够，要有理由。
                    Some(Val::Str(t)) if !l.mutable => {
                        let len = Span(0, length(t.max));
                        self.within(e, *id, index, int(&i)?, len, "文字")?;
                        Val::Int(Span(0, 255))
                    }
                    // 这个数组不会有值：这里走不到。
                    Some(Val::Void) if !l.mutable => Val::Void,
                    _ => return Err(SHAPE.into()),
                };
                (val, bill)
            }
            ExprKind::Block(b) => self.block(b)?,
            ExprKind::If(cond, then, other) => {
                let (_, mut bill) = self.expr(cond)?;
                let undo = self.mark();
                let mut fork = self.fork();
                self.assume(cond, true);
                let (a, x) = self.block(then)?;
                self.restore(undo);
                self.arm(&mut fork, then.ty == Ty::Never);
                let (b, y) = match other {
                    None => {
                        // 没有 else：条件不成立就什么都没走。
                        fork.live += 1;
                        (Val::Any, Bill::default())
                    }
                    Some(other) => {
                        self.assume(cond, false);
                        let out = self.expr(other)?;
                        self.restore(undo);
                        self.arm(&mut fork, other.ty == Ty::Never);
                        out
                    }
                };
                self.join(fork);
                bill.add(x.or(y));
                (join(a, b)?, bill)
            }
            ExprKind::Match(subject, arms) => {
                let (subject, mut bill) = self.expr(subject)?;
                let (mut out, mut dearest) = (Val::Void, Bill::default());
                // 各支的条件里要是有赋值，后面的支看到的就不是分岔时的样子了：那样不对各支，动过的不变式一律作废。
                let mut plain = true;
                arms.iter().filter_map(|arm| arm.guard.as_ref()).for_each(|g| walk::assigned(g, &mut |_| plain = false));
                let mut fork = self.fork();
                for arm in arms {
                    let (mark, undo) = (self.sources.len(), self.mark());
                    // 每一支的模式和条件都当作试过。
                    let mut tried = Bill::of(pat_cost(&arm.pat));
                    self.pat(&arm.pat, &subject)?;
                    if let Some(g) = &arm.guard {
                        tried.add(self.expr(g)?.1);
                        self.assume(g, true);
                    }
                    let (mut v, mut body) = self.expr(&arm.body)?;
                    self.restore(undo);
                    match plain {
                        true => self.arm(&mut fork, arm.body.ty == Ty::Never),
                        false => {
                            self.shut(fork.from, fork.limit);
                            self.scrap(fork.shifts);
                        }
                    }
                    self.leave(mark, [&mut tried, &mut body], &mut v);
                    bill.add(tried);
                    dearest = dearest.or(body);
                    out = join(out, v)?;
                }
                if plain {
                    self.join(fork);
                }
                bill.add(dearest);
                (out, bill)
            }
            ExprKind::Return(inner) => {
                let (v, bill) = self.expr(inner)?;
                // 在函数里：这也是函数可能交出来的值。
                if let Some(seen) = self.returned.pop() {
                    self.returned.push(join(seen, v)?);
                }
                (Val::Void, bill)
            }
        };
        bill.pay(STEP);
        if let Val::Int(Span(lo, hi)) = &mut val {
            // 两头都在原来的范围里面，装得下。
            let (low, high) = narrow((i128::from(*lo), i128::from(*hi)), said);
            (*lo, *hi) = (low as i64, high as i64);
        }
        if self.results.contains(&std::ptr::from_ref(e)) {
            self.kept(e, &val)?;
        }
        if self.watch == Some(std::ptr::from_ref(e)) {
            self.caught = int(&val).ok();
        }
        Ok((val, bill))
    }

    /// 调用程序自己定义的函数：拿这一次的参数，把函数体走一遍。
    fn invoke(&mut self, k: u32, args: &[Expr], call: &Expr) -> R<(Val, Bill)> {
        let (vals, mut bill) = self.all(args)?;
        let (Some(f), Some(start)) = (self.program.funcs.get(k as usize), self.starts.get(k as usize).copied()) else { return Err(format!("没有第 {k} 个函数")) };
        if vals.len() != f.params as usize {
            return Err(SHAPE.into());
        }
        // 正在单独走的函数调用它自己。
        if let (Some(c), Some((_, once))) = (&f.contract, self.inside.clone().filter(|(me, _)| *me == k as usize)) {
            let (val, inside) = self.by_contract(f, start, c, &once, &vals, (call, args))?;
            args.iter().for_each(|a| self.lent(a));
            bill.add(inside);
            return Ok((val, bill));
        }
        if let Some(c) = &f.contract {
            // 带契约的函数排在前面，已经单独走过了。
            let Some(Some(once)) = self.once.get(k as usize) else { return Err(format!("第 {k} 个函数还没有核对过")) };
            let (val, inside) = self.by_contract(f, start, c, once, &vals, (call, args))?;
            args.iter().for_each(|a| self.lent(a));
            bill.add(inside);
            return Ok((val, bill));
        }
        // 函数自己的变量，连同参数，出了这次调用就看不见了。
        let (mark, undo) = (self.sources.len(), self.mark());
        // 传进来的文字要是从调用方的某个变量里切出来的，账还记在那个变量头上；不是的话，从参数起记。
        for (id, v) in (start..).zip(vals) {
            self.bind(id, v)?;
        }
        // 函数体里的理由是各处调用共用的：它只能用函数体里记下的关系，调用方记的那些在这里不算数。
        // 调用方的不变式、调用方的循环，在函数体里也都不算。
        let frames = (std::mem::replace(&mut self.frame, self.known.len()), std::mem::replace(&mut self.held_frame, self.held.len()), std::mem::replace(&mut self.loops_frame, self.loops.len()));
        self.returned.push(Val::Void);
        let (tail, mut inside) = self.block(&f.body)?;
        self.restore(undo);
        (self.frame, self.held_frame, self.loops_frame) = frames;
        let early = self.returned.pop().unwrap_or(Val::Void);
        let mut val = join(tail, early)?;
        self.leave(mark, [&mut inside, &mut Bill::default()], &mut val);
        // 函数自己的变量都不在了（`return` 交出来的值没有经过块的结尾，这里一起收拾）。
        let own = start..start.saturating_add(f.locals);
        forget(&mut val, &|id| own.contains(&id));
        bill.add(inside);
        Ok((val, bill))
    }

    fn call(&mut self, f: Func, args: &[Expr]) -> R<(Val, Bill)> {
        let (vals, mut bill) = self.all(args)?;
        if f.needs().is_some() {
            bill.pay(u128::from(SYSTEM) * STEP);
        }
        let texts: Vec<Text> = vals.iter().filter_map(|v| if let Val::Str(t) = v { Some(*t) } else { None }).collect();
        if f.scans() && !matches!(f, Func::SeqNth | Func::SeqCollect) {
            bill.add(Self::scan(&texts));
        }
        // 接收者（`Str` 的方法）那段文字：只看接收者自己，不是参数里的头一段文字。
        // 接收者不会有值的时候（走不到的地方；已知是 `None` 的 `Option` 里面的那一段），当作空的。
        let recv = match vals.first() {
            Some(Val::Str(t)) => *t,
            Some(Val::Void) | None => Text { from: None, max: 0 },
            // 用得着接收者那段文字的方法，接收者却不是文字：不往下猜。
            Some(_) if matches!(f, Func::StrLines | Func::StrSplit | Func::StrTrim | Func::StrStripPrefix | Func::StrSplitOnce | Func::StrSubstr) => return Err(SHAPE.into()),
            Some(_) => Text { from: None, max: 0 },
        };
        let opt = |v| Val::Opt(Box::new(v));
        let val = match f {
            Func::FsRead | Func::FsReadDir => {
                // 一次最多读多少，只能直接写成一个大于 0 的数字。
                let max = match args.get(1).map(|a| &a.kind) {
                    Some(ExprKind::Int(n)) if *n > 0 => n.unsigned_abs(),
                    _ => return Err("读文件的 max 只能直接写成一个大于 0 的数字".into()),
                };
                self.bytes = self.bytes.saturating_add(u128::from(max).saturating_mul(self.times));
                bill.pay(ROUND_UP + u128::from(max));
                let whole = Text { from: None, max };
                let content = Val::Res(Box::new(Val::Str(whole)), Box::new(Val::Any));
                if f == Func::FsReadDir {
                    // 每个文件各碰一次系统；内容加起来不超过 max。
                    bill.pay(u128::from(MAX_FILES * SYSTEM) * STEP);
                    let name = Val::Str(Text { from: None, max: MAX_FILE_NAME });
                    Val::Res(Box::new(Val::Seq(Box::new(Val::Tup(vec![name, content])), MAX_FILES, Some(whole))), Box::new(Val::Any))
                } else {
                    content
                }
            }
            Func::FsMode => Val::Res(Box::new(Val::Int(Span(0, MAX_MODE))), Box::new(Val::Any)),
            Func::HostListeners => Val::Seq(Box::new(Val::Any), MAX_LISTENERS, None),
            Func::HostProcs => Val::Seq(Box::new(Val::Any), MAX_PROCS, None),
            // 切出来的每一段都是原文的一部分；最多“长度 + 1”段。
            Func::StrLines | Func::StrSplit => Val::Seq(Box::new(Val::Str(recv)), recv.max.saturating_add(1), Some(recv)),
            Func::StrTrim => Val::Str(recv),
            Func::StrStripPrefix => opt(Val::Str(recv)),
            Func::StrSplitOnce => opt(Val::Tup(vec![Val::Str(recv), Val::Str(recv)])),
            // 文件里写的数字可以是任何数。
            Func::StrParseInt => opt(Val::Int(Span::ANY)),
            Func::SeqNth => match vals.into_iter().next() {
                Some(Val::Seq(item, _, whole)) => {
                    // 取第 n 项要从头切起。
                    bill.add(Self::scan(whole.as_slice()));
                    Val::Opt(item)
                }
                Some(Val::Void) => Val::Void,
                _ => return Err(SHAPE.into()),
            },
            Func::SeqCollect => {
                // 最多收几个，只能直接写成数字。
                let max = match args.get(1).map(|a| &a.kind) {
                    Some(ExprKind::Int(n)) if (1..=i64::from(MAX_ARRAY)).contains(n) => n.unsigned_abs(),
                    _ => return Err("collect 的 max 只能直接写成一个 1 到 256 之间的数字".into()),
                };
                match vals.into_iter().next() {
                    Some(Val::Seq(item, count, whole)) => {
                        // 和取第 n 项一样要从头切起；收进来的每个成员另收一步。
                        bill.add(Self::scan(whole.as_slice()));
                        let most = count.min(max);
                        bill.pay(STEP.saturating_mul(u128::from(most)));
                        opt(Val::Arr(item, Span(0, most as i64)))
                    }
                    Some(Val::Void) => Val::Void,
                    _ => return Err(SHAPE.into()),
                }
            }
            Func::ArrayLen => match vals.first() {
                Some(Val::Arr(_, len)) => Val::Int(*len),
                Some(Val::Void) => Val::Void,
                _ => return Err(SHAPE.into()),
            },
            // 有多少字节：只知道不超过这段文字最长多少。
            Func::StrLen => match vals.first() {
                Some(Val::Str(t)) => Val::Int(Span(0, length(t.max))),
                Some(Val::Void) => Val::Void,
                _ => return Err(SHAPE.into()),
            },
            // 取出来的一截不比原文长，也不比要的字节数长。要的字节数说得出比原文短的照它算，不记在原文名下
            // （一截一截可以重叠，摊不得）；说不出的和 `trim` 一样算原文的一部分。
            Func::StrSubstr => {
                let most = match vals.get(2) {
                    Some(Val::Int(Span(_, hi))) => (*hi).max(0) as u64,
                    _ => u64::MAX,
                };
                opt(Val::Str(if most < recv.max { Text { from: None, max: most } } else { recv }))
            }
            // 改了没有，或者为什么改不了。
            Func::FsTighten | Func::FsDemote => Val::Res(Box::new(Val::Opt(Box::new(Val::Any))), Box::new(Val::Any)),
            Func::FsExists | Func::FindingPass | Func::FindingHit | Func::FindingSkipped | Func::OutcomeDone | Func::OutcomeNothing | Func::OutcomeFailed | Func::OutcomeReverted | Func::ChangeWith | Func::StrStartsWith | Func::StrEndsWith | Func::StrContains | Func::StrEqIgnoreCase | Func::StrIsEmpty | Func::ListenerLoopback => Val::Any,
        };
        Ok((val, bill))
    }

    /// 装得进 64 位的话就是这个范围。
    fn fit(&self, (lo, hi): (i128, i128)) -> R<Span> {
        match (i64::try_from(lo), i64::try_from(hi)) {
            (Ok(lo), Ok(hi)) => Ok(Span(lo, hi)),
            _ => self.refuse(OVERFLOW, Span::ANY),
        }
    }

    /// 两个范围里的数做一次运算，结果在什么范围里。`said` 是这个式子上的理由说的范围。
    fn arith(&self, op: BinOp, x: Span, y: Span, said: (Option<i128>, Option<i128>)) -> R<Span> {
        let ((a, b), (c, d)) = ((i128::from(x.0), i128::from(x.1)), (i128::from(y.0), i128::from(y.1)));
        // 四个角里最小的和最大的。乘法、除数不变号的除法，极值都在角上。
        let corners = |f: fn(i128, i128) -> i128| {
            let all = [f(a, c), f(a, d), f(b, c), f(b, d)];
            all.iter().fold((all[0], all[0]), |(lo, hi), n| (lo.min(*n), hi.max(*n)))
        };
        let (lo, hi) = match op {
            BinOp::Add => (a + c, b + d),
            BinOp::Sub => (a - d, b - c),
            BinOp::Mul => corners(|x, y| x * y),
            BinOp::Div | BinOp::Rem if c <= 0 && d >= 0 => return self.refuse("除数可能是 0", Span::ANY),
            // 最小的负数除以 -1，结果装不下。
            BinOp::Div | BinOp::Rem if x.0 == i64::MIN && c <= -1 && d >= -1 => return self.refuse(OVERFLOW, Span::ANY),
            BinOp::Div => corners(|x, y| x / y),
            BinOp::Rem => {
                let most = c.abs().max(d.abs()) - 1;
                (if a < 0 { -most } else { 0 }, if b > 0 { most } else { 0 })
            }
            // 有一边不是负数，“与”就不是负数，也不会比那一边大。
            BinOp::BitAnd => match (a >= 0, c >= 0) {
                (true, true) => (0, b.min(d)),
                (true, false) => (0, b),
                (false, true) => (0, d),
                (false, false) => return Ok(Span::ANY),
            },
            // 两边都不是负数，“或”不会超出两边用到的位。
            BinOp::BitOr if a >= 0 && c >= 0 => (0, ((b.max(d) + 1) as u128).next_power_of_two() as i128 - 1),
            _ => return Ok(Span::ANY),
        };
        self.fit(narrow((lo, hi), said))
    }

    // ── 条件 ──────────────────────────────────────────────

    /// 接下来的代码里 `cond` 是真（或假）：把能收窄的不可变整数收窄。
    fn assume(&mut self, cond: &Expr, truth: bool) {
        let mut facts = Vec::new();
        self.facts(cond, truth, &mut facts);
        for (id, to) in facts {
            let slot = &mut self.vals[id as usize];
            // 整数变量说的是它的值；放数组的变量说的是它有几个成员；放文字的变量说的是它有多少字节。
            let now = match slot {
                Some(Val::Int(now) | Val::Arr(_, now)) => *now,
                Some(Val::Str(t)) => Span(0, length(t.max)),
                _ => continue,
            };
            let both = Span(now.0.max(to.0), now.1.min(to.1));
            // 没有重叠：这段代码走不到，不用管。
            if both.0 > both.1 {
                continue;
            }
            let narrowed = match slot {
                Some(Val::Arr(item, _)) => Val::Arr(item.clone(), both),
                // 文字只收“最长多少”那一头：它本来就可以是空的，“至少多少”靠关系。
                Some(Val::Str(t)) => Val::Str(Text { from: t.from, max: both.1 as u64 }),
                _ => Val::Int(both),
            };
            self.undo.push((id, slot.replace(narrowed)));
        }
        if self.notes.on() {
            let from = self.known.len();
            self.learn(cond, truth);
            self.unsettle(from, std::slice::from_ref(cond));
        }
    }

    /// 到这里为止收窄过几个变量、记了几条关系、有几条不变式起着作用、看得见几个变量、关系挪过几笔。
    fn mark(&self) -> (usize, usize, usize, usize, usize) {
        (self.undo.len(), self.known.len(), self.held.len(), self.scope.len(), self.shifts.len())
    }

    /// 退回到 [`Run::mark`] 的时候：后来收窄的还原，后来记的关系、起作用的不变式扔掉，后来的变量看不见了。
    fn restore(&mut self, (undo, known, held, scope, shifts): (usize, usize, usize, usize, usize)) {
        for (id, old) in self.undo.drain(undo..).rev() {
            self.vals[id as usize] = old;
        }
        self.known.truncate(known);
        self.held.truncate(held);
        for id in self.scope.drain(scope..) {
            self.here[id as usize] = false;
        }
        // 这一段里挪过的关系：还在的接着记着（它们照挪过的样子算数——这一段是真的走过了），出了作用域的不用记了。
        let from = shifts.min(self.shifts.len());
        let still: Vec<(usize, i128)> = self.shifts.drain(from..).filter(|(at, _)| *at < known).collect();
        self.shifts.extend(still);
    }

    fn facts(&self, cond: &Expr, truth: bool, out: &mut Vec<(LocalId, Span)>) {
        match &cond.kind {
            ExprKind::Unary(UnOp::Not, inner) => self.facts(inner, !truth, out),
            // “且”成立，两边都成立；“或”不成立，两边都不成立。另外两种情况说不出是哪一边。
            ExprKind::Binary(op @ (BinOp::And | BinOp::Or), a, b) if truth == (*op == BinOp::And) => {
                self.facts(a, truth, out);
                self.facts(b, truth, out);
            }
            ExprKind::Binary(op, a, b) => {
                if let (Some(id), Some(c)) = (about(a), self.known(b)) {
                    out.extend(side(*op, truth, false, c).map(|s| (id, s)));
                } else if let (Some(c), Some(id)) = (self.known(a), about(b)) {
                    out.extend(side(*op, truth, true, c).map(|s| (id, s)));
                }
            }
            _ => {}
        }
    }

    /// 一眼看得出是哪个数：写明的数字，或者值已经确定的不可变变量。
    fn known(&self, e: &Expr) -> Option<i64> {
        match &e.kind {
            ExprKind::Int(n) => Some(*n),
            ExprKind::Unary(UnOp::Neg, inner) => match inner.kind {
                ExprKind::Int(n) => n.checked_neg(),
                _ => None,
            },
            ExprKind::Local(id) => match self.vals.get(*id as usize) {
                Some(Some(Val::Int(Span(lo, hi)))) if lo == hi => Some(*lo),
                _ => None,
            },
            _ => None,
        }
    }
}

/// 比大小的这一边说的是哪个变量：变量自己；或者数组变量、文字变量的 `.len()`，那说的是它有几个成员、多少字节。
fn about(e: &Expr) -> Option<LocalId> {
    match &e.kind {
        ExprKind::Local(id) => Some(*id),
        ExprKind::Call(Func::ArrayLen | Func::StrLen, args) => match args.as_slice() {
            [Expr { kind: ExprKind::Local(id), .. }] => Some(*id),
            _ => None,
        },
        _ => None,
    }
}

/// `x op c`（`flipped` 时是 `c op x`）是真（或假），x 在什么范围里。
fn side(op: BinOp, truth: bool, flipped: bool, c: i64) -> Option<Span> {
    let below = |hi| Span(i64::MIN, hi);
    let above = |lo| Span(lo, i64::MAX);
    // 一共只有四种样子：x < c、x <= c、x > c、x >= c。取反、左右对调都是在它们之间换。
    let (less, with_c) = match op {
        BinOp::Lt => (true, false),
        BinOp::Le => (true, true),
        BinOp::Gt => (false, false),
        BinOp::Ge => (false, true),
        BinOp::Eq if truth => return Some(Span(c, c)),
        BinOp::Ne if !truth => return Some(Span(c, c)),
        _ => return None,
    };
    match (less ^ flipped ^ !truth, with_c ^ !truth) {
        (true, true) => Some(below(c)),
        (true, false) => c.checked_sub(1).map(below),
        (false, true) => Some(above(c)),
        (false, false) => c.checked_add(1).map(above),
    }
}

const OVERFLOW: &str = "算术可能超出 64 位整数的范围";

/// 一段文字最长这么多字节，写成范围的一头。
fn length(max: u64) -> i64 {
    i64::try_from(max).unwrap_or(i64::MAX)
}

fn int(v: &Val) -> R<Span> {
    match v {
        Val::Int(s) => Ok(*s),
        // 不会有值，说它是什么都行。
        Val::Void => Ok(Span(0, 0)),
        _ => Err(SHAPE.into()),
    }
}

/// 拿一个值去对这个模式：每个模式节点一步，文字另按长度收。
fn pat_cost(p: &Pat) -> u128 {
    STEP.saturating_add(match p {
        Pat::Str(s) if !s.is_empty() => ROUND_UP + s.len() as u128,
        Pat::Variant(_, subs) | Pat::Tuple(subs) | Pat::Or(subs) => subs.iter().map(pat_cost).fold(0, u128::saturating_add),
        Pat::Wild | Pat::Bind(_) | Pat::Int(_) | Pat::Str(_) | Pat::Bool(_) => 0,
    })
}
