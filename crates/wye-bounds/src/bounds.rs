//! 算出一项检查最坏要多少步、最多读进多少字节，顺带核对它不会崩溃。
//!
//! 办法是把程序“往宽里”走一遍：不知道真的值，只记每个值最多是什么样（[`Abs`]），
//! 每个分支都当作会走到，每个循环都当作转满。价目表在 `wye_core::cost`。
//!
//! 和前面几层一样，输入只有核心表示，而且整个过程是照着程序的结构算下来的，没有搜索、没有猜：
//! 几丁将来要照同样的办法再算一遍。
//!
//! 不带契约的函数没有单独的账：每个调用它的地方，都拿这一次给的参数把函数体重新走一遍（参数多长、在什么范围里，各处不一样）。
//! 所以逐行处理的账照样摊得开——把一行文字传进函数，函数里按它的长度记的账，出了循环还是换成整个文件的长度。
//!
//! 带契约的函数单独核对一次（[`Summary`]）：参数只知道契约里写的——`Int` 在 `requires` 的范围里，文字不超过 `max`。
//! 得到的是一笔账（固定多少，加上每个文字参数每字节多少）和交出来的值的样子。调用它的地方核对这一次给的参数满足契约，
//! 把那笔账套到这一次的参数上，不再走函数体。账按“参数的长度”留着，所以把一行文字传进去，出了循环照样摊得开。
//!
//! 范围说不清的地方——`hi - lo` 会不会是负的、`for i in n..n + 8` 转几圈——靠变量之间的关系，见 `linear.rs`：
//! 程序可以带着理由（[`wye_core::ir::Proof`]），这里照着核对；理由是 [`prove`] 找出来的，找的那部分不可信，核对的这部分才算数。
//!
//! 会停，靠的是三件事：语法里没有 `while`，函数不能调用自己（S1、S9）；每个 `for` 遍历的东西都有上界（这里核对）；
//! 标准库里没有不会停的函数。不崩溃，靠的是：没有 `unwrap`（S1、S2）；
//! 除数不会是 0、算术不会溢出、下标不会越界（这里核对）。
//!
//! 数组（S14）：值里记着它有几个成员（[`Abs::Arr`]）。`parts[i]` 要 `i` 不是负数、比长度小：
//! 光看范围看得出来就过（`if parts.len() < 7 { continue; }` 以后取 `parts[6]`）；不然靠关系——
//! 在一次式子里，放数组的变量就代表它的长度，所以 `for i in 0..parts.len()` 里的 `parts[i]` 有理由可找。

use wye_core::cost::{GRAIN, MAX_FILES, MAX_FILE_NAME, MAX_LISTENERS, MAX_MODE, MAX_NAME, MAX_PID, MAX_PORT, MAX_PROCS, SYSTEM};
use std::collections::HashSet;

use wye_core::ir::{At, BinOp, Block, Expr, ExprKind, FnContract, Function, Iter, LocalId, Need, Pat, Program, Rel, Stmt, UnOp, What};
use wye_core::rules::MAX_ARRAY;
use wye_core::stdlib::{Field, Func, Variant};
use wye_core::ty::Ty;
use wye_core::walk;
use wye_perms::card::size;
use wye_syntax::{Diag, Span};

use crate::form::Cost;
use crate::linear::{combine, lin, search, show, sup, worst, Lin, Notes};
use crate::value::{join, reroot, strip, strip_if, Abs, Count, Range, Text};

type R<T> = Result<T, Diag>;

/// 一个节点：一步。
const NODE: u128 = GRAIN as u128;
/// 扫文字按 64 字节一步收，不足的算一步：往上取整最多多收这么多粒。
const ROUND: u128 = GRAIN as u128 - 1;

/// 预跑的遍数。
const PASSES: usize = 3;

/// 找理由最多来回这么多趟，一共最多花这么多力气（看一条关系算一下）。
const ROUNDS: usize = 32;
const WORK: u64 = 4_000_000;

/// 算出来的最坏情况。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Measured {
    /// 最坏要这么多步。
    pub steps: u64,
    /// 各次 `fs::read`、`fs::read_dir` 的 `max:` 加起来（在循环里的按圈数算），再加上数组占的（`wye_core::cost::array_bytes`）。
    pub bytes: u64,
}

/// 只算，不和契约比。在自己开的栈上跑。
pub fn measure(program: &Program) -> R<Measured> {
    wye_syntax::stack::on_own_stack(|| measure_on_this_stack(program))
}

pub fn measure_on_this_stack(program: &Program) -> R<Measured> {
    let notes = Notes::given(program).map_err(|why| table(program, why))?;
    let measured = run(program, &notes)?;
    all_used(program, &notes)?;
    Ok(measured)
}

/// 给程序找理由：范围说不清、变量之间的关系说得清的地方，把“用哪几条关系、各乘多少”记到 `program.proofs` 里。
///
/// 只在不写理由就过不了的地方找，再加上 `for` 的圈数（有理由能转得更少的话）；所以本来就通的程序，多半一条也不会有。
/// 这是搜索，找不到就算了：它什么都不保证，过不过由 [`measure`] 照着理由核对了才算。在自己开的栈上跑。
pub fn prove(program: &mut Program) -> R<()> {
    wye_syntax::stack::on_own_stack(|| {
        prove_on_this_stack(program);
        Ok(())
    })
}

pub fn prove_on_this_stack(program: &mut Program) {
    let mut work = WORK;
    for _ in 0..ROUNDS {
        let Ok(notes) = Notes::seeking(program, work) else { return };
        // 这一趟过不过不要紧：要的是路上找到的理由。带上它们再走一趟，前面卡住的地方可能就通了，能走到后面去。
        let _ = run(program, &notes);
        work = notes.work.get();
        let fresh = notes.fresh();
        if fresh.is_empty() {
            return;
        }
        program.proofs.extend(fresh);
        program.proofs.sort_by_key(|p| (p.node, p.what));
    }
}

const PROOF_HINT: &str = "理由是检查器自己找出来、跟着程序走的，不是手写的。从源程序重新检查一遍";

fn table(program: &Program, why: &str) -> Diag {
    Diag::new(span(program.at), format!("程序带着的理由不成样子：{why}")).hint(PROOF_HINT)
}

/// 带着的理由每一条都要用上：没用上的，要么是挂错了地方，要么是多余的——一个程序只有一种写法。
fn all_used(program: &Program, notes: &Notes) -> R<()> {
    match notes.unused() {
        Some(_) => Err(Diag::new(span(program.at), "程序带着一条用不上的理由").hint(PROOF_HINT)),
        None => Ok(()),
    }
}

fn run(program: &Program, notes: &Notes) -> R<Measured> {
    let longest = longest(program);
    let summaries = summaries(program, notes)?;
    // 可变的整数变量先当作“什么值都可能”预跑几遍，只为了收集它们实际被赋过哪些值（预跑不报错）。
    // 每一遍的结果都是可靠的（只会说宽，不会说窄）；后一遍在前一遍的基础上算，
    // 能把“由别的计数器累加出来的计数器”也收窄。遍数是固定的，不是跑到不变为止。
    let mut ranges = vec![Range::FULL; program.locals.len()];
    for _ in 0..PASSES {
        let mut cx = Cx::new(program, longest, ranges, true, &summaries, notes);
        cx.params();
        let _ = cx.block(&program.body);
        ranges = cx.ranges();
    }
    let mut cx = Cx::new(program, longest, ranges, false, &summaries, notes);
    cx.params();
    let (_, mut cost) = cx.block(&program.body)?;
    // 走到这里账里不该再有变量；万一有，按最长的文字算。
    let left: Vec<LocalId> = cost.per.keys().copied().collect();
    cost.settle(&left, &cx.root_max);
    let steps = cost.fixed.div_ceil(u128::from(GRAIN));
    let held = cx.bytes.saturating_add(u128::from(wye_core::cost::array_bytes(program)));
    match (u64::try_from(steps), u64::try_from(held)) {
        (Ok(steps), Ok(bytes)) if cost.fixed < u128::MAX && held < u128::from(u64::MAX) => Ok(Measured { steps, bytes }),
        _ => Err(Diag::new(span(program.at), "最坏情况下要花的步数或内存太大，算不出来").hint("把循环的圈数、读取的 max: 调小；循环套循环时，圈数是乘起来的")),
    }
}

/// 带契约的函数各自单独核对一遍，不看程序体：给出每一个的名字，和照契约里最坏的情况
/// （整数取遍 `requires` 的范围，每段文字都顶到 `max`）调用一次最多多少步。不带契约的不在里面——它们要看调用的地方。
/// 模块没有程序体，单独检查它的时候用这个。在自己开的栈上跑。
pub fn functions(program: &Program) -> R<Vec<(String, u64)>> {
    wye_syntax::stack::on_own_stack(|| functions_on_this_stack(program))
}

pub fn functions_on_this_stack(program: &Program) -> R<Vec<(String, u64)>> {
    let notes = Notes::given(program).map_err(|why| table(program, why))?;
    let done = summaries(program, &notes)?;
    all_used(program, &notes)?;
    let mut out = Vec::new();
    for (func, summary) in program.funcs.iter().zip(&done) {
        let (Some(contract), Some(summary)) = (&func.contract, summary) else { continue };
        let mut grains = summary.fixed;
        for (per, need) in summary.per.iter().zip(&contract.needs) {
            if let Need::Max(max) = need {
                grains = grains.saturating_add(per.saturating_mul(u128::from(*max)));
            }
        }
        match u64::try_from(grains.div_ceil(u128::from(GRAIN))) {
            Ok(steps) if grains < u128::MAX => out.push((func.name.clone(), steps)),
            _ => return Err(Diag::new(span(func.at), format!("函数 `{}` 最坏情况下要花的步数太大，算不出来", func.name)).hint("把循环的圈数、参数上的 max 调小；循环套循环时，圈数是乘起来的")),
        }
    }
    Ok(out)
}

/// 程序里任何一段文字都不会比这更长：文字只能来自读进来的文件、写在程序里的字面量、文件名、端口表和进程表里的名字、
/// 公理交出来的（照它写的最长多少），而且只能切短，不能拼长。
fn longest(program: &Program) -> u64 {
    let mut longest = program.params.iter().copied().fold(MAX_NAME, u64::max);
    longest = program.funcs.iter().filter_map(|f| f.outside.and_then(|o| o.max)).fold(longest, u64::max);
    walk::exprs(program, &mut |e| match &e.kind {
        ExprKind::Str(s) => longest = longest.max(s.len() as u64),
        ExprKind::Call(func @ (Func::FsRead | Func::FsReadDir), args) => {
            if *func == Func::FsReadDir {
                longest = longest.max(MAX_FILE_NAME);
            }
            if let Some(ExprKind::Int(n)) = args.get(1).map(|a| &a.kind) {
                longest = longest.max(u64::try_from(*n).unwrap_or(0));
            }
        }
        _ => {}
    });
    longest
}

/// 带契约的函数核对一次以后，调用它的地方要用的东西。
#[derive(Clone, Debug)]
struct Summary {
    /// 固定要花的粒数。
    fixed: u128,
    /// 每个参数一项：它那段文字每个字节另收多少粒。只有类型就是 `Str` 的参数可能不是 0。
    per: Vec<u128>,
    /// 交出来的值最多是什么样。里面的文字要是从某个参数里切出来的，`root` 就是那个参数的变量编号；别的都没有 `root`。
    value: Abs,
}

/// 带契约的函数各核对一次。排在前面的先做：后面的函数调用它们时，用的就是这里得到的结果。
/// 不带契约的那几项是 `None`。
fn summaries(program: &Program, notes: &Notes) -> R<Vec<Option<Summary>>> {
    // 每个函数里（连同它一路调用下去的）写着的最长的一段文字。
    let mut written: Vec<u64> = Vec::with_capacity(program.funcs.len());
    for func in &program.funcs {
        let mut most = 0;
        walk::exprs_in(&func.body, &mut |e| match &e.kind {
            ExprKind::Str(s) => most = most.max(s.len() as u64),
            ExprKind::Invoke(k, _) => most = most.max(written.get(*k as usize).copied().unwrap_or(0)),
            _ => {}
        });
        // 公理没有函数体：它交出来的文字最长多少，是它自己写的那个数。
        written.push(func.outside.and_then(|o| o.max).map_or(most, |max| most.max(max)));
    }
    let mut done: Vec<Option<Summary>> = Vec::with_capacity(program.funcs.len());
    for (k, func) in program.funcs.iter().enumerate() {
        let summary = match &func.contract {
            // 公理：没有函数体可走。账是它自己说的那个数；交出来的值只知道类型、它保证的范围，
            // 和里面的文字最长多少（说不出是从哪里切出来的）。这几样都是信着的。
            Some(contract) if func.outside.is_some() => {
                let (steps, text) = func.outside.map_or((0, 0), |o| (o.steps, o.max.unwrap_or(0)));
                let mut value = Cx::new(program, text, Vec::new(), true, &done, notes).top(&func.ret);
                if let (Some(promise), Abs::Int(_)) = (&contract.ensures, &value) {
                    value = Abs::Int(Range { lo: promise.lo, hi: promise.hi });
                }
                Some(Summary { fixed: u128::from(steps).saturating_mul(u128::from(GRAIN)), per: vec![0; func.params as usize], value })
            }
            Some(contract) => {
                // 这个函数里任何一段文字都不会比这更长：文字只能来自参数和写在函数里的字面量，而且只能切短
                // （函数碰不了系统，读不进别的文字——权限那一层在这之前核对过）。
                let longest = contract.needs.iter().fold(written[k], |most, need| if let Need::Max(max) = need { most.max(*max) } else { most });
                // 和整个程序一样：先预跑几遍收集可变整数的范围，再正式走一遍。
                let mut ranges = vec![Range::FULL; program.locals.len()];
                for _ in 0..PASSES {
                    let mut cx = Cx::new(program, longest, ranges, true, &done, notes);
                    let _ = cx.alone(k, contract);
                    ranges = cx.ranges();
                }
                let alone = Cx::new(program, longest, ranges, false, &done, notes).alone(k, contract);
                Some(alone.map_err(|mut diag| {
                    // 同样的写法，不带契约时可能是通的（那时照调用的地方给的参数来算）：说清楚差在哪里。
                    let note = format!("函数 `{}` 带着契约，是单独核对的：参数只知道 max 和 requires 里写的，不看调用的地方给了什么", func.name);
                    diag.hint = Some(diag.hint.map_or(note.clone(), |hint| format!("{hint}。{note}")));
                    diag
                })?)
            }
            None => None,
        };
        done.push(summary);
    }
    Ok(done)
}

fn span(at: At) -> Span {
    Span { start: at.start, end: at.end }
}

/// 可变的整数变量在预跑时被赋过的值。
#[derive(Clone, Copy, Default)]
struct Seen {
    /// 直接赋给它的值（`let mut x = …`、`x = …`）都在这个范围里。
    base: Option<Range>,
    /// 所有 `x += …`、`x -= …` 加起来，最多让它变大多少、变小多少。
    up: u128,
    down: u128,
}

struct Cx<'a> {
    program: &'a Program,
    /// 预跑：只收集可变变量的范围，不报错。
    quiet: bool,
    longest: u64,
    /// 不可变的变量现在是什么样。
    vals: Vec<Option<Abs>>,
    /// 可变的整数变量的范围，在整个程序里都成立。
    ranges: Vec<Range>,
    seen: Vec<Seen>,
    /// 当“根”的变量里那段文字最长多少。
    root_max: Vec<u64>,
    /// 现在还在作用域里的根（循环变量那种根不在这里，由它的循环自己收）。
    roots: Vec<LocalId>,
    /// 因为 if 的条件而临时收窄的变量，和它们原来的样子。
    undo: Vec<(LocalId, Option<Abs>)>,
    /// 现在这一句最多会被执行多少次：外面各层循环的圈数乘起来。
    times: u128,
    /// 各次读取的上限加起来。
    bytes: u128,
    /// 各个函数的变量从哪个编号开始。
    starts: Vec<LocalId>,
    /// 正在走的每一层函数调用一项：它里面的 `return` 到现在为止交出过什么样的值。
    returned: Vec<Option<Abs>>,
    /// 已经核对过的带契约的函数。
    summaries: &'a [Option<Summary>],
    /// 程序带着的理由（找理由的时候，还有这一趟新找到的）。
    notes: &'a Notes,
    /// 走到这里已经知道的关系：每一条都是“这个式子 ≤ 0”。出了花括号、出了分支，里面知道的就不算了。
    known: Vec<Lin>,
    /// 现在这一段代码（函数体或者程序体）的关系从第几条开始。理由里说的“第几条”从这里数起：
    /// 函数体里的理由各处调用共用一份，所以看不到调用方知道什么。
    base: usize,
    /// 正在单独核对的是第几个函数，和它可能交出来的值是哪几个表达式。只有写了 `ensures` 的才有。
    promising: Option<usize>,
    leaves: HashSet<*const Expr>,
}

/// 算术出了什么事。
#[derive(Clone, Copy)]
enum Trouble {
    /// 除数可能是 0。
    Zero,
    /// 结果可能装不下。
    Wide,
}

/// 两种说法都成立：取重叠的部分。没有重叠——这段代码走不到——就照原来的。
fn clamp((lo, hi): (i128, i128), claim: Option<(i128, i128)>) -> (i128, i128) {
    match claim {
        Some((l, h)) if lo.max(l) <= hi.min(h) => (lo.max(l), hi.min(h)),
        _ => (lo, hi),
    }
}

/// 装得进 `Int` 的话，就是这个范围。
fn fits((lo, hi): (i128, i128)) -> Option<Range> {
    Some(Range { lo: i64::try_from(lo).ok()?, hi: i64::try_from(hi).ok()? })
}

/// 函数可能交出来的值是哪几个表达式：函数体最后的那个值，和每个 `return` 后面的；它们要是 if、match、花括号，再往里找。
fn leaves(func: &Function) -> HashSet<*const Expr> {
    fn tail(b: &Block, out: &mut HashSet<*const Expr>) {
        if let Some(e) = &b.tail {
            of(e, out);
        }
    }
    fn of(e: &Expr, out: &mut HashSet<*const Expr>) {
        match &e.kind {
            ExprKind::Block(b) => tail(b, out),
            ExprKind::If(_, then, other) => {
                tail(then, out);
                if let Some(other) = other {
                    of(other, out);
                }
            }
            ExprKind::Match(_, arms) => arms.iter().for_each(|arm| of(&arm.body, out)),
            // `return` 后面的值下面另外找；这几样自己不交出值。
            ExprKind::Return(_) | ExprKind::Break | ExprKind::Continue => {}
            _ => {
                out.insert(std::ptr::from_ref(e));
            }
        }
    }
    let mut out = HashSet::new();
    tail(&func.body, &mut out);
    walk::exprs_in(&func.body, &mut |e| {
        if let ExprKind::Return(inner) = &e.kind {
            of(inner, &mut out);
        }
    });
    out
}

impl<'a> Cx<'a> {
    fn new(program: &'a Program, longest: u64, ranges: Vec<Range>, quiet: bool, summaries: &'a [Option<Summary>], notes: &'a Notes) -> Cx<'a> {
        let n = program.locals.len();
        Cx { program, quiet, longest, vals: vec![None; n], ranges, seen: vec![Seen::default(); n], root_max: vec![0; n], roots: Vec::new(), undo: Vec::new(), times: 1, bytes: 0, starts: program.starts().unwrap_or_default(), returned: Vec::new(), summaries, notes, known: Vec::new(), base: 0, promising: None, leaves: HashSet::new() }
    }

    /// 是不是在找理由：只在正式的那一遍找。
    fn seeking(&self) -> bool {
        self.notes.seek && !self.quiet
    }

    /// 不可变的 `Int` 变量现在在什么范围里；放数组的变量，是它的长度在什么范围里；别的什么都不知道。
    fn range_now(&self, id: LocalId) -> (i64, i64) {
        match self.vals.get(id as usize) {
            Some(Some(Abs::Int(r) | Abs::Arr(_, r))) => (r.lo, r.hi),
            _ => (i64::MIN, i64::MAX),
        }
    }

    /// 记下一条关系。算不出来的、里面一个变量都没有的不记。
    fn know(&mut self, fact: Option<Lin>) {
        if let Some(fact) = fact.filter(|f| !f.terms.is_empty()) {
            self.known.push(fact);
        }
    }

    /// 接下来的代码里 `cond` 是真（或假）：里面的每一次比较，两边都是一次式子的，记成关系。
    /// 拆 `&&`、`||`、`!` 的办法和 [`Cx::facts`] 一样。都是整数，所以 `a < b` 就是 `a - b + 1 ≤ 0`。
    fn learn(&mut self, cond: &Expr, truth: bool) {
        match &cond.kind {
            ExprKind::Unary(UnOp::Not, inner) => self.learn(inner, !truth),
            ExprKind::Binary(BinOp::And, a, b) if truth => {
                self.learn(a, true);
                self.learn(b, true);
            }
            ExprKind::Binary(BinOp::Or, a, b) if !truth => {
                self.learn(a, false);
                self.learn(b, false);
            }
            ExprKind::Binary(op, a, b) => {
                // 每一项是（整个式子乘几，常数上再加几）。
                let forms: &[(i128, i128)] = match if truth { *op } else { negate(*op) } {
                    BinOp::Lt => &[(1, 1)],
                    BinOp::Le => &[(1, 0)],
                    BinOp::Gt => &[(-1, 1)],
                    BinOp::Ge => &[(-1, 0)],
                    BinOp::Eq => &[(1, 0), (-1, 0)],
                    _ => return,
                };
                let (Some(x), Some(y)) = (lin(self.program, a), lin(self.program, b)) else { return };
                let Some(gap) = x.plus(&y, -1) else { return };
                for (sign, more) in forms {
                    self.know(gap.times(*sign).and_then(|f| f.shift(*more)));
                }
            }
            _ => {}
        }
    }

    /// `let x = 式子`：`x` 和这个式子相等，记成两条关系。
    /// 式子是对带契约的函数的调用的话，记下的是它 `ensures` 里结果和参数之间的那几条。
    fn define(&mut self, id: LocalId, init: &Expr) {
        let program = self.program;
        if !program.locals.get(id as usize).is_some_and(|l| !l.mutable && l.ty == Ty::Int) {
            return;
        }
        let x = Lin::var(id);
        if let ExprKind::Invoke(k, args) = &init.kind {
            let promises = program.funcs.get(*k as usize).and_then(|f| f.contract.as_ref()).map_or(&[] as &[Rel], |c| c.promises.as_slice());
            for rel in promises {
                let fact = self.instance(rel, args, Some(&x));
                self.know(fact);
            }
        } else if let Some(value) = lin(program, init) {
            self.know(x.plus(&value, -1));
            self.know(value.plus(&x, -1));
        }
    }

    /// 契约里的一条关系，套到这一次给的参数上。哪个用到的参数不是一次式子，就套不上。
    fn instance(&self, rel: &Rel, args: &[Expr], result: Option<&Lin>) -> Option<Lin> {
        let mut out = Lin::constant(i128::from(rel.constant));
        for (i, coef) in &rel.terms {
            out = out.plus(&lin(self.program, args.get(*i as usize)?)?, i128::from(*coef))?;
        }
        if rel.result != 0 {
            out = out.plus(result?, i128::from(rel.result))?;
        }
        Some(out)
    }

    /// 一个式子写出来给人看，变量用源程序里的名字。
    fn written(&self, form: &Lin) -> String {
        let names: Vec<(&str, i128)> = form.terms.iter().map(|(id, c)| (self.program.locals.get(*id as usize).map_or("?", |l| l.name.as_str()), *c)).collect();
        show(&names, form.k)
    }

    /// 照一条理由算出 `form` 不超过多少。算不出来（剩下的变量没有范围）是 `None`；理由写得不成样子是错。
    fn apply(&self, e: &Expr, form: Option<&Lin>, (mu, terms): &(u64, Vec<(u32, u64)>)) -> R<Option<i128>> {
        let Some(form) = form else { return self.fail(e.at, "这里挂着一条理由，可它说的不是一个用加、减、乘一个数字拼起来的式子", PROOF_HINT, None) };
        match combine(form, &self.known[self.base..], *mu, terms) {
            Ok(left) => Ok(sup(&left, &|id| self.range_now(id)).map(|most| most.div_euclid(i128::from(*mu)))),
            Err(why) => self.fail(e.at, &format!("这里挂着的一条理由用不上：{why}"), PROOF_HINT, None),
        }
    }

    /// `e` 上挂着的说 `what` 的那条理由，算出 `form` 不超过多少。没有挂就是 `None`。
    fn bound(&self, e: &Expr, what: What, form: Option<&Lin>) -> R<Option<i128>> {
        match self.notes.id(e).and_then(|node| self.notes.get(node, what, !self.quiet)) {
            Some(proof) => self.apply(e, form, &proof),
            None => Ok(None),
        }
    }

    /// 找一条理由，说明 `form` 比 `below` 小（没有给 `below` 就是有个数就行）。找到了记下来。只在找理由的时候做事。
    fn find(&self, e: &Expr, what: What, form: &Lin, below: Option<i128>) {
        let Some(node) = self.notes.id(e).filter(|node| self.seeking() && self.notes.open(*node, what)) else { return };
        if let Some(found) = search(form, &self.known[self.base..], &|id| self.range_now(id), &self.notes.work) {
            if below.is_none_or(|below| found.bound < below) {
                self.notes.add(node, what, found);
            }
        }
    }

    /// 这个式子上挂着的理由说它在什么范围里。没有挂就是 `None`；只说了一头的，另一头是无穷。
    fn claim(&self, e: &Expr) -> R<Option<(i128, i128)>> {
        let Some(node) = self.notes.id(e) else { return Ok(None) };
        let (upper, lower) = (self.notes.get(node, What::Upper, !self.quiet), self.notes.get(node, What::Lower, !self.quiet));
        if upper.is_none() && lower.is_none() {
            return Ok(None);
        }
        let form = lin(self.program, e);
        let hi = match &upper {
            Some(proof) => self.apply(e, form.as_ref(), proof)?,
            None => None,
        };
        // 不小于多少，就是它的相反数不超过多少。
        let lo = match &lower {
            Some(proof) => self.apply(e, form.and_then(|f| f.times(-1)).as_ref(), proof)?.and_then(i128::checked_neg),
            None => None,
        };
        Ok(Some((lo.unwrap_or(i128::MIN), hi.unwrap_or(i128::MAX))))
    }

    /// 找理由的时候：`e` 现在算出来在 `lo` 到 `hi` 之间，嫌宽。在它身上找理由把两头收一收，给出找完以后理由怎么说。
    fn reclaim(&self, e: &Expr, (lo, hi): (i128, i128)) -> R<Option<(i128, i128)>> {
        if let Some(form) = lin(self.program, e).filter(|_| self.seeking()) {
            self.find(e, What::Upper, &form, Some(hi));
            if let Some(minus) = form.times(-1) {
                self.find(e, What::Lower, &minus, lo.checked_neg());
            }
        }
        self.claim(e)
    }

    /// 同上，给出收过以后的范围。不是在找理由的时候原样给回去。
    fn tighten(&self, e: &Expr, r: Range) -> R<Range> {
        if !self.seeking() {
            return Ok(r);
        }
        let wide = (i128::from(r.lo), i128::from(r.hi));
        Ok(fits(clamp(wide, self.reclaim(e, wide)?)).unwrap_or(r))
    }

    /// `form ≤ 0` 有没有理由：`e` 上挂着说 `what` 的那一条，照它算出来不超过 0 才算。
    /// `wanted` 是说光看范围看不出来、正需要它：找理由的时候，没有就现找。
    fn proved(&self, e: &Expr, what: What, form: Option<&Lin>, wanted: bool) -> R<bool> {
        if !self.notes.active() {
            return Ok(false);
        }
        if let Some(form) = form.filter(|_| wanted) {
            self.find(e, what, form, Some(1));
        }
        Ok(self.bound(e, what, form)?.is_some_and(|most| most <= 0))
    }

    /// 带契约的函数可能交出来的一个值：`ensures` 里结果和参数之间的每一条关系，在这里都要成立。
    fn kept(&self, e: &Expr, abs: &mut Abs) -> R<()> {
        let program = self.program;
        let Some((k, func)) = self.promising.and_then(|k| Some((k, program.funcs.get(k)?))) else { return Ok(()) };
        let (Some(contract), Some(start)) = (&func.contract, self.starts.get(k).copied()) else { return Ok(()) };
        // 这里不会有值的话，没有什么要核对的。
        let Abs::Int(got) = abs else { return Ok(()) };
        // 结果的范围是最后合起来看的；这一处要是超出去了，趁关系还在手边，先找理由把它收窄。
        if contract.ensures.is_some_and(|p| got.lo < p.lo || got.hi > p.hi) {
            *got = self.tighten(e, *got)?;
        }
        let value = lin(program, e);
        for (j, rel) in contract.promises.iter().enumerate() {
            let over = Lin { terms: rel.terms.iter().map(|(i, c)| (start.saturating_add(*i), i128::from(*c))).collect(), k: i128::from(rel.constant) };
            // 先光看范围：参数和结果各取最不利的那一头。
            let by_range = sup(&over, &|id| self.range_now(id)).zip(worst(i128::from(rel.result), (got.lo, got.hi))).and_then(|(most, result)| most.checked_add(result)).is_some_and(|most| most <= 0);
            let form = value.as_ref().and_then(|v| over.plus(v, i128::from(rel.result)));
            if !self.proved(e, What::Ensures(j as u32), form.as_ref(), !by_range)? && !by_range {
                let name = |i: u32| program.locals.get(start.saturating_add(i) as usize).map_or("?", |l| l.name.as_str());
                let names: Vec<(&str, i128)> = rel.terms.iter().map(|(i, c)| (name(*i), i128::from(*c))).chain([("result", i128::from(rel.result))]).collect();
                let msg = format!("函数 `{}` 保证 {}，这里交出来的值看不出满足这一条", func.name, show(&names, i128::from(rel.constant)));
                self.fail(e.at, &msg, "在交出去之前用 if 把它和参数比一下，不满足的时候交别的值；或者把 ensures 里的这一条放宽、去掉", ())?;
            }
        }
        Ok(())
    }

    /// 单独核对第 `k` 个函数（它带契约）：参数只知道契约里写的，别的什么都不假设。
    fn alone(&mut self, k: usize, contract: &FnContract) -> R<Summary> {
        let program = self.program;
        let (Some(func), Some(start)) = (program.funcs.get(k), self.starts.get(k).copied()) else { return Ok(Summary { fixed: 0, per: Vec::new(), value: Abs::Plain }) };
        let params = start..start.saturating_add(func.params);
        for (id, need) in params.clone().zip(contract.needs.iter().chain(std::iter::repeat(&Need::Any))) {
            let Some(local) = program.locals.get(id as usize) else { continue };
            let mut abs = self.top(&local.ty);
            match need {
                Need::Within(lo, hi) if local.ty == Ty::Int => abs = Abs::Int(Range { lo: *lo, hi: *hi }),
                Need::Max(max) => cap(&mut abs, *max),
                Need::Within(..) | Need::Any => {}
            }
            // 类型就是 Str 的参数从这里起自己当根：函数里按它的长度记的账，留到调用的地方再换。
            self.set(id, abs);
        }
        // `requires` 里参数之间的关系：函数里当已知的用。
        if self.notes.active() {
            for rel in &contract.relations {
                let fact = Lin { terms: rel.terms.iter().map(|(i, c)| (start.saturating_add(*i), i128::from(*c))).collect(), k: i128::from(rel.constant) };
                self.know(Some(fact));
            }
        }
        if contract.ensures.is_some() || !contract.promises.is_empty() {
            (self.promising, self.leaves) = (Some(k), leaves(func));
        }
        self.returned.push(None);
        let body = self.block(&func.body);
        let early = self.returned.pop().flatten();
        let (tail, mut cost) = body?;
        let mut abs = match early {
            Some(early) => join(tail, early).unwrap_or_else(|| self.top(&func.ret)),
            None => tail,
        };
        let per: Vec<u128> = params.clone().map(|id| cost.take(id)).collect();
        // 账里不该再有别的变量；万一有，按它的上限算。
        let left: Vec<LocalId> = cost.per.keys().copied().collect();
        cost.settle(&left, &self.root_max);
        // 交出来的值里只留“是从哪个参数里切出来的”：函数自己别的变量都不在了。
        strip_if(&mut abs, &|r| !params.contains(&r));
        if let (Some(promise), Abs::Int(got)) = (&contract.ensures, &abs) {
            if got.lo < promise.lo || got.hi > promise.hi {
                let hint = match condition("result", *got) {
                    Some(fits) => format!("算得出来的是：ensures {fits}。把保证放宽到这个范围；或者在函数里把结果限制住再交出去"),
                    None => "这个结果什么数都可能，没有范围可以保证。去掉 ensures；或者在函数里先用 if 把它限制住再交出去".to_string(),
                };
                self.fail(promise.at, &format!("函数 `{}` 交出来的可能是{}，ensures 保证的却是{}", func.name, describe(*got), describe(Range { lo: promise.lo, hi: promise.hi })), &hint, ())?;
            }
        }
        Ok(Summary { fixed: cost.fixed, per, value: abs })
    }

    /// 调用带契约的函数：核对这一次给的参数满足契约，再把它核对时得到的那笔账套到这一次的参数上。函数体不再走。
    fn by_contract(&mut self, func: &Function, start: LocalId, contract: &FnContract, summary: &Summary, vals: &[Abs], (e, args): (&Expr, &[Expr])) -> R<(Abs, Cost)> {
        // 公理的契约不是想改就改的：它说的是外面那段代码，改它要对着那段代码。
        let (kind, wider, looser) = if func.outside.is_some() {
            ("公理", "外面那段代码真的收得了更宽的范围的话，改公理上的 requires", "外面那段代码本来就没有这个要求的话，改公理上的 requires")
        } else {
            ("函数", "本来就该收更宽的范围的话，改函数上的 requires", "本来就不该有这个要求的话，改函数上的 requires")
        };
        for (i, ((abs, need), arg)) in vals.iter().zip(&contract.needs).zip(args).enumerate() {
            let param = self.program.locals.get(start as usize + i).map_or("", |l| l.name.as_str());
            match (need, abs) {
                (Need::Within(lo, hi), Abs::Int(got)) if got.lo < *lo || got.hi > *hi => {
                    let want = Range { lo: *lo, hi: *hi };
                    // 找理由的时候：也许变量之间的关系说得出这个数其实没有那么宽。
                    let got = self.tighten(arg, *got)?;
                    if got.lo >= *lo && got.hi <= *hi {
                        continue;
                    }
                    let fits = condition("x", want).unwrap_or_default();
                    self.fail(arg.at, &format!("{kind} `{}` 要求参数 `{param}` 是{}，这里给的可能是{}", func.name, describe(want), describe(got)), &format!("调用之前先把要传的数限制住：if {fits} {{ … }}（x 是要传进去的那个数）。{wider}"), ())?;
                }
                (Need::Max(max), abs) => {
                    if let Some(got) = widest(abs).filter(|got| got > max) {
                        let hint = if func.outside.is_some() { "把给它的文字先切短，或者把探针参数上的 max 调小。外面那段代码真的收得了这么长的话，改公理参数上的 max" } else { "把函数参数上的 max 调大，或者把读取的 max: 调小。带契约的函数只核对一次，它的账是按参数上写的最长长度算的" };
                        self.fail(arg.at, &format!("{kind} `{}` 的参数 `{param}` 最长 {}，这里给的文字可能有 {}", func.name, size(*max), size(got)), hint, ())?;
                    }
                }
                _ => {}
            }
        }
        // 参数之间的关系：光看各个参数的范围就成立的不用理由；不然要有理由说明这一次给的参数满足它。
        for (k, rel) in contract.relations.iter().enumerate() {
            let over = Lin { terms: rel.terms.iter().map(|(i, c)| (*i, i128::from(*c))).collect(), k: i128::from(rel.constant) };
            let given = |i: LocalId| vals.get(i as usize).map_or((i64::MIN, i64::MAX), |abs| (Self::range_of(abs).lo, Self::range_of(abs).hi));
            let by_range = sup(&over, &given).is_some_and(|most| most <= 0);
            let form = self.instance(rel, args, None);
            if !self.proved(e, What::Requires(k as u32), form.as_ref(), !by_range)? && !by_range {
                let name = |i: u32| self.program.locals.get(start.saturating_add(i) as usize).map_or("?", |l| l.name.as_str());
                let names: Vec<(&str, i128)> = rel.terms.iter().map(|(i, c)| (name(*i), i128::from(*c))).collect();
                let hint = match &form {
                    Some(form) if !form.terms.is_empty() => format!("调用之前先判断：if {} {{ … }}", self.written(form)),
                    Some(_) => "这一次给的数不满足这一条".to_string(),
                    None => "把要传的数先放进 let 变量里，调用之前用 if 判断它们之间的关系".to_string(),
                };
                let msg = format!("{kind} `{}` 要求 {}，这里给的参数看不出满足这一条", func.name, show(&names, i128::from(rel.constant)));
                self.fail(e.at, &msg, &format!("{hint}。{looser}"), ())?;
            }
        }
        let mut cost = Cost::fixed(summary.fixed);
        for (abs, c) in vals.iter().zip(&summary.per) {
            match abs {
                // 给的文字是从调用方的某个变量里切出来的：账记在那个变量头上。不是的话，按它最长多少算。
                Abs::Str(Text { root: Some(root), .. }) => cost.add_per(*root, *c),
                Abs::Str(Text { root: None, max }) => cost.add_fixed(c.saturating_mul(u128::from(*max))),
                // 这里不会有值：这次调用走不到。
                _ => {}
            }
        }
        // 交出来的文字要是从某个参数里切出来的：那就是从这一次给的那段文字里切出来的，不会比它长。
        let params = start..start.saturating_add(func.params);
        let mut abs = summary.value.clone();
        texts(&mut abs, &mut |t| {
            let given = t.root.filter(|r| params.contains(r)).and_then(|r| vals.get((r - start) as usize));
            *t = match given {
                Some(Abs::Str(given)) => Text { root: given.root, max: t.max.min(given.max) },
                _ => Text { root: None, max: t.max },
            };
        });
        Ok((abs, cost))
    }

    /// 探针的参数：一开始就有值，最长多少写在参数上。
    fn params(&mut self) {
        for (i, max) in self.program.params.iter().enumerate() {
            self.set(i as LocalId, Abs::Str(Text { root: None, max: *max }));
        }
    }

    /// 报错；预跑时不报，用 `instead` 顶上。
    fn fail<T>(&self, at: At, msg: &str, hint: &str, instead: T) -> R<T> {
        if self.quiet {
            Ok(instead)
        } else {
            Err(Diag::new(span(at), msg).hint(hint))
        }
    }

    /// 预跑完：每个可变的整数变量落在什么范围里。
    fn ranges(&self) -> Vec<Range> {
        let clamp = |n: u128| i128::try_from(n).unwrap_or(i128::MAX).min(1 << 100);
        (self.seen.iter().zip(&self.program.locals))
            .map(|(seen, local)| match seen.base {
                Some(base) if local.mutable && local.ty == Ty::Int => {
                    let (lo, hi) = (i128::from(base.lo) - clamp(seen.down), i128::from(base.hi) + clamp(seen.up));
                    Range { lo: i64::try_from(lo).unwrap_or(i64::MIN), hi: i64::try_from(hi).unwrap_or(i64::MAX) }
                }
                _ => Range::FULL,
            })
            .collect()
    }

    /// 这种类型的值，什么都不知道时最多是什么样。
    fn top(&self, ty: &Ty) -> Abs {
        match ty {
            Ty::Int => Abs::Int(Range::FULL),
            Ty::Str => Abs::Str(Text { root: None, max: self.longest }),
            Ty::Option(t) => Abs::Opt(Box::new(self.top(t))),
            Ty::Result(t, e) => Abs::Res(Box::new(self.top(t)), Box::new(self.top(e))),
            Ty::Tuple(items) => Abs::Tuple(items.iter().map(|t| self.top(t)).collect()),
            Ty::Seq(item) => {
                let count = match **item {
                    Ty::Listener => Count { max: MAX_LISTENERS, text: None },
                    Ty::Proc => Count { max: MAX_PROCS, text: None },
                    // 目录下的一串文件：各个文件的内容加起来不超过读它时的 `max:`。
                    Ty::Tuple(_) => Count { max: MAX_FILES, text: Some(Text { root: None, max: self.longest }) },
                    // 别的一串值都是从文字里切出来的。
                    _ => Count { max: self.longest.saturating_add(1), text: Some(Text { root: None, max: self.longest }) },
                };
                Abs::Seq(Box::new(self.top(item)), count)
            }
            Ty::Array(item, max) => Abs::Arr(Box::new(self.top(item)), Range { lo: 0, hi: i64::from(*max) }),
            Ty::Never => Abs::Nothing,
            Ty::Bool | Ty::Unit | Ty::Finding | Ty::Outcome | Ty::Change | Ty::FsError | Ty::Listener | Ty::Proc | Ty::Param(_) => Abs::Plain,
        }
    }

    /// 值的样子要和类型对得上；对不上（类型检查过的程序里不会出现）就退回“什么都不知道”。
    fn fit(&self, abs: Abs, ty: &Ty) -> Abs {
        match (abs, ty) {
            (Abs::Nothing, _) => Abs::Nothing,
            (a @ Abs::Int(_), Ty::Int) | (a @ Abs::Str(_), Ty::Str) => a,
            (Abs::Plain, Ty::Bool | Ty::Unit | Ty::Finding | Ty::Outcome | Ty::Change | Ty::FsError | Ty::Listener | Ty::Proc) => Abs::Plain,
            (Abs::Opt(x), Ty::Option(t)) => Abs::Opt(Box::new(self.fit(*x, t))),
            (Abs::Res(x, e), Ty::Result(t, f)) => Abs::Res(Box::new(self.fit(*x, t)), Box::new(self.fit(*e, f))),
            (Abs::Tuple(items), Ty::Tuple(tys)) if items.len() == tys.len() => Abs::Tuple(items.into_iter().zip(tys).map(|(x, t)| self.fit(x, t)).collect()),
            (Abs::Seq(x, count), Ty::Seq(t)) => Abs::Seq(Box::new(self.fit(*x, t)), count),
            (Abs::Arr(x, len), Ty::Array(t, max)) => {
                let all = Range { lo: 0, hi: i64::from(*max) };
                Abs::Arr(Box::new(self.fit(*x, t)), len.meet(all).unwrap_or(all))
            }
            (_, ty) => self.top(ty),
        }
    }

    fn range_of(abs: &Abs) -> Range {
        match abs {
            Abs::Int(r) => *r,
            // 这里不会有值，说它是什么都行。
            Abs::Nothing => Range::one(0),
            _ => Range::FULL,
        }
    }

    fn text_of(&self, abs: &Abs) -> Option<Text> {
        match abs {
            Abs::Str(t) => Some(*t),
            Abs::Nothing => None,
            _ => Some(Text { root: None, max: self.longest }),
        }
    }

    /// 扫这几段文字要多少粒。
    fn scan(&self, texts: &[Text]) -> Cost {
        let mut cost = Cost::default();
        if texts.is_empty() {
            return cost;
        }
        cost.add_fixed(ROUND);
        for t in texts {
            match t.root {
                Some(r) => cost.add_per(r, 1),
                None => cost.add_fixed(u128::from(t.max)),
            }
        }
        cost
    }

    fn read(&self, id: LocalId) -> Abs {
        let Some(local) = self.program.locals.get(id as usize) else { return Abs::Plain };
        if local.mutable {
            // 可变的变量随时会被改：整数用预跑得到的范围，别的只按类型说。
            return if local.ty == Ty::Int { Abs::Int(self.ranges[id as usize]) } else { self.top(&local.ty) };
        }
        self.vals[id as usize].clone().unwrap_or_else(|| self.top(&local.ty))
    }

    /// 变量拿到一个值。
    fn set(&mut self, id: LocalId, abs: Abs) {
        let i = id as usize;
        let Some(local) = self.program.locals.get(i) else { return };
        let mut abs = self.fit(abs, &local.ty);
        if local.mutable {
            if let Abs::Int(r) = abs {
                let base = &mut self.seen[i].base;
                *base = Some(base.map_or(r, |b| b.hull(r)));
            }
            return;
        }
        // 一段不是从别的变量里切出来的文字：从这里起，按“这个变量的长度”记账。
        if let Abs::Str(Text { root: root @ None, max }) = &mut abs {
            *root = Some(id);
            self.root_max[i] = *max;
            self.roots.push(id);
        }
        self.vals[i] = Some(abs);
    }

    /// 拿值去对模式，里面的变量各自拿到自己那一部分。`abs` 是 `None` 表示不知道是什么样。
    fn bind(&mut self, pat: &Pat, abs: Option<&Abs>) {
        match pat {
            Pat::Bind(id) => {
                let abs = match abs {
                    Some(abs) => abs.clone(),
                    None => self.program.locals.get(*id as usize).map_or(Abs::Plain, |l| self.top(&l.ty)),
                };
                self.set(*id, abs);
            }
            Pat::Variant(variant, subs) => {
                let inner = match (variant, abs) {
                    (_, Some(Abs::Nothing)) => Some(&Abs::Nothing),
                    (Variant::Some, Some(Abs::Opt(x))) | (Variant::Ok, Some(Abs::Res(x, _))) | (Variant::Err, Some(Abs::Res(_, x))) => Some(&**x),
                    _ => None,
                };
                for sub in subs {
                    self.bind(sub, inner);
                }
            }
            Pat::Tuple(subs) => {
                for (i, sub) in subs.iter().enumerate() {
                    let item = match abs {
                        Some(Abs::Nothing) => Some(&Abs::Nothing),
                        Some(Abs::Tuple(items)) => items.get(i),
                        _ => None,
                    };
                    self.bind(sub, item);
                }
            }
            Pat::Wild | Pat::Int(_) | Pat::Str(_) | Pat::Bool(_) | Pat::Or(_) => {}
        }
    }

    /// 从 `roots` 的第 `mark` 个起的根出了作用域：账里换成数字，值里不再提它们。
    fn leave(&mut self, mark: usize, costs: &mut [&mut Cost], abs: &mut Abs) {
        let gone = self.roots.split_off(mark);
        for cost in costs {
            cost.settle(&gone, &self.root_max);
        }
        strip(abs, &gone);
    }

    fn block(&mut self, b: &Block) -> R<(Abs, Cost)> {
        let (roots, undo) = (self.roots.len(), self.mark());
        let mut cost = Cost::default();
        for s in &b.stmts {
            cost.add(&self.stmt(s)?);
            // `if 条件 { 离开 }` 后面的代码：条件一定不成立。
            if let Stmt::Expr(Expr { kind: ExprKind::If(cond, then, None), .. }) = s {
                if then.ty == Ty::Never {
                    self.assume(cond, false);
                }
            }
        }
        let mut abs = match &b.tail {
            Some(tail) => {
                let (abs, c) = self.expr(tail)?;
                cost.add(&c);
                abs
            }
            None if b.ty == Ty::Never => Abs::Nothing,
            None => Abs::Plain,
        };
        self.restore(undo);
        self.leave(roots, &mut [&mut cost], &mut abs);
        Ok((abs, cost))
    }

    fn stmt(&mut self, s: &Stmt) -> R<Cost> {
        let mut cost = Cost::fixed(NODE);
        match s {
            Stmt::Let { pat, init, else_ } => {
                let (abs, c) = self.expr(init)?;
                cost.add(&c);
                cost.add_fixed(pat_cost(pat));
                if let Some(other) = else_ {
                    cost.add(&self.block(other)?.1);
                }
                self.bind(pat, Some(&abs));
                if let (true, Pat::Bind(id), None) = (self.notes.active(), pat, else_) {
                    self.define(*id, init);
                }
            }
            Stmt::For { pat, iter, body, .. } => cost.add(&self.for_(pat, iter, body)?),
            Stmt::Assign { local, value } => cost.add(&self.assign(*local, value)?),
            Stmt::Expr(e) => cost.add(&self.expr(e)?.1),
        }
        Ok(cost)
    }

    fn assign(&mut self, local: LocalId, value: &Expr) -> R<Cost> {
        let i = local as usize;
        let int = self.program.locals.get(i).is_some_and(|l| l.ty == Ty::Int);
        if self.quiet && int {
            // `x += d`、`x -= d`：不把它当成“赋了一个新值”，而是记下它最多能把 x 推多远。
            // 这一句最多执行 `times` 次，每次最多推 d 那么多。
            if let ExprKind::Binary(op @ (BinOp::Add | BinOp::Sub), a, b) = &value.kind {
                let is_it = |e: &Expr| matches!(e.kind, ExprKind::Local(id) if id == local);
                // `x = x + d`、`x = x - d`，还有反过来写的 `x = d + x`。
                let d = if is_it(a) {
                    Some(b)
                } else if *op == BinOp::Add && is_it(b) {
                    Some(a)
                } else {
                    None
                };
                if let Some(d) = d {
                    let (d, cost) = self.expr(d)?;
                    let d = Self::range_of(&d);
                    let (grow, shrink) = ((i128::from(d.hi)).max(0) as u128, (-i128::from(d.lo)).max(0) as u128);
                    let (up, down) = if *op == BinOp::Add { (grow, shrink) } else { (shrink, grow) };
                    let seen = &mut self.seen[i];
                    seen.up = seen.up.saturating_add(up.saturating_mul(self.times));
                    seen.down = seen.down.saturating_add(down.saturating_mul(self.times));
                    return Ok(cost);
                }
            }
        }
        let (abs, cost) = self.expr(value)?;
        if let (true, Abs::Int(r)) = (int, abs) {
            let base = &mut self.seen[i].base;
            *base = Some(base.map_or(r, |b| b.hull(r)));
        }
        Ok(cost)
    }

    fn for_(&mut self, pat: &Pat, iter: &Iter, body: &Block) -> R<Cost> {
        let mut cost = Cost::default();
        let (mark, known) = (self.roots.len(), self.known.len());
        // 圈数最多多少；圈数如果是“某段文字的长度加一”，是哪个根的；循环变量如果自己当根，是谁、那串值背后是哪段文字。
        let (rounds, per, own): (u128, Option<LocalId>, Option<(LocalId, Text)>) = match iter {
            Iter::Range(lo, hi) => {
                let (l, c) = self.expr(lo)?;
                cost.add(&c);
                let (h, c) = self.expr(hi)?;
                cost.add(&c);
                let (mut l, mut h) = (Self::range_of(&l), Self::range_of(&h));
                const HINT: &str = "`..` 两头的数字都要有范围。直接写数字（for i in 0..10）；或者先把它限制住再循环：if n > 0 && n <= 100 { for i in 0..n { … } }。两头多大不知道、只知道相差多少也行：if b >= a && b <= a + 100 { for i in a..b { … } }";
                let plain = |l: Range, h: Range| {
                    if l.lo == i64::MIN {
                        Err((lo.at, "这个循环要转多少圈，算不出来：不知道它从多小的数开始"))
                    } else if h.hi == i64::MAX {
                        Err((hi.at, "这个循环要转多少圈，算不出来：不知道它到多大的数为止"))
                    } else {
                        Ok((i128::from(h.hi) - i128::from(l.lo)).max(0) as u128)
                    }
                };
                let mut rounds = plain(l, h);
                let (from, to) = if self.notes.active() { (lin(self.program, lo), lin(self.program, hi)) } else { (None, None) };
                if self.notes.active() {
                    // 两头相差多少，有时候比两头各自的范围说得清楚：for i in n..n + 8 转 8 圈，不管 n 是多少。
                    let gap = to.as_ref().zip(from.as_ref()).and_then(|(to, from)| to.plus(from, -1));
                    if self.seeking() {
                        if rounds.is_err() {
                            (l, h) = (self.tighten(lo, l)?, self.tighten(hi, h)?);
                            rounds = plain(l, h);
                        }
                        let below = rounds.ok().map(|r| i128::try_from(r).unwrap_or(i128::MAX));
                        if let Some(gap) = gap.as_ref().filter(|_| below != Some(0)) {
                            self.find(hi, What::Span, gap, below);
                        }
                    }
                    if let Some(most) = self.bound(hi, What::Span, gap.as_ref())? {
                        let proven = most.max(0) as u128;
                        rounds = Ok(rounds.map_or(proven, |r| r.min(proven)));
                    }
                }
                let rounds = match rounds {
                    Ok(rounds) => rounds,
                    Err((at, msg)) => self.fail(at, msg, HINT, u128::MAX)?,
                };
                self.bind(pat, Some(&Abs::Int(Range { lo: l.lo, hi: h.hi.saturating_sub(1).max(l.lo) })));
                // 循环变量在两头之间：lo <= i、i < hi。
                if let Pat::Bind(id) = pat {
                    if self.program.locals.get(*id as usize).is_some_and(|l| !l.mutable && l.ty == Ty::Int) {
                        let i = Lin::var(*id);
                        self.know(from.and_then(|from| from.plus(&i, -1)));
                        self.know(to.and_then(|to| i.plus(&to, -1)).and_then(|f| f.shift(1)));
                    }
                }
                (rounds, None, None)
            }
            Iter::Each(seq) => {
                let (abs, c) = self.expr(seq)?;
                cost.add(&c);
                let (item, count) = match self.fit(abs, &seq.ty) {
                    Abs::Seq(item, count) => (*item, count),
                    // 数组：有几个成员转几圈。成员早就切好了，不用再扫，也没有“各段加起来不超过整段”这回事。
                    Abs::Arr(item, len) => (*item, Count { max: len.hi.max(0) as u64, text: None }),
                    // 这里不会有值：一圈也不转。
                    _ => (Abs::Nothing, Count { max: 0, text: None }),
                };
                // 一串值是边走边切的。`for … in text.lines()` 切的这一遍，调用 `lines` 时已经收过了；
                // 遍历的要是一个存起来的值（变量、分支的结果），这就是又切一遍，再收一次。
                if !matches!(seq.kind, ExprKind::Call(Func::StrLines | Func::StrSplit, _)) {
                    cost.add(&self.scan(&count.text.into_iter().collect::<Vec<_>>()));
                }
                let mut own = None;
                match (pat, &item, count.text) {
                    // 循环变量就是切出来的一段文字：它自己当根。循环体里按它的长度记的账，
                    // 出了循环可以换成“整段文字的长度”——各段加起来不会比整段长。
                    (Pat::Bind(id), Abs::Str(t), Some(whole)) if self.program.locals.get(*id as usize).is_some_and(|l| !l.mutable && l.ty == Ty::Str) => {
                        self.root_max[*id as usize] = t.max;
                        self.vals[*id as usize] = Some(Abs::Str(Text { root: Some(*id), max: t.max }));
                        own = Some((*id, whole));
                    }
                    // 目录下的一串文件：装着内容的那个变量当根。各个文件的长度加起来不超过 `max:`。
                    (_, Abs::Tuple(parts), Some(whole)) => {
                        let mut parts = parts.clone();
                        if let (Some(id), Some(Abs::Res(text, _))) = (holder(pat), parts.last_mut()) {
                            if let Abs::Str(t) = &mut **text {
                                self.root_max[id as usize] = t.max;
                                t.root = Some(id);
                                own = Some((id, whole));
                            }
                        }
                        self.bind(pat, Some(&Abs::Tuple(parts)));
                    }
                    _ => self.bind(pat, Some(&item)),
                }
                (u128::from(count.max), count.text.and_then(|t| t.root), own)
            }
        };
        let outer = self.times;
        self.times = outer.saturating_mul(rounds);
        let body = self.block(body);
        self.times = outer;
        self.known.truncate(known);
        // 函数在循环里 `return` 出去的那一段：它是从整段文字里切出来的，出了循环就记在整段文字名下。
        if let (Some((id, whole)), Some(Some(seen))) = (own, self.returned.last_mut()) {
            reroot(seen, id, whole.root);
        }
        // 转一圈的账：这一圈本身、对一次模式、循环体。
        let mut round = body?.1;
        round.add_fixed(NODE + pat_cost(pat));
        self.leave(mark, &mut [&mut round], &mut Abs::Plain);
        let on_own = own.map_or(0, |(id, _)| round.take(id));
        match (per, own) {
            // 圈数不超过 len(r) + 1。把“每圈的账 × 圈数”摊开：
            //   固定的部分 × (len(r) + 1)
            //   提到别的变量 v 的部分：系数 × len(v) × (len(r) + 1)，其中一个 len(v) 换成它的上限
            //   提到循环变量自己的部分：各圈的长度加起来不超过 len(r)
            (Some(r), _) => {
                let mut on_r = round.fixed.saturating_add(on_own);
                cost.add_fixed(round.fixed);
                for (v, c) in round.per {
                    cost.add_per(v, c);
                    on_r = on_r.saturating_add(c.saturating_mul(u128::from(self.root_max[v as usize])));
                }
                cost.add_per(r, on_r);
            }
            (None, own) => {
                cost.add(&round.times(rounds));
                if let Some((_, whole)) = own {
                    cost.add_fixed(on_own.saturating_mul(u128::from(whole.max)));
                }
            }
        }
        Ok(cost)
    }

    fn expr(&mut self, e: &Expr) -> R<(Abs, Cost)> {
        // 这个式子上挂着理由的话，它说这个数在什么范围里。算的时候就要用：加法会不会溢出，看的是收过以后的范围。
        let claim = if self.notes.active() && e.ty == Ty::Int { self.claim(e)? } else { None };
        let (abs, mut cost) = self.inner(e, claim)?;
        cost.add_fixed(NODE);
        let mut abs = self.fit(abs, &e.ty);
        if let (Some(_), Abs::Int(r)) = (claim, &mut abs) {
            *r = fits(clamp((i128::from(r.lo), i128::from(r.hi)), claim)).unwrap_or(*r);
        }
        if self.leaves.contains(&std::ptr::from_ref(e)) {
            self.kept(e, &mut abs)?;
        }
        Ok((abs, cost))
    }

    /// 不含这个节点自己的那一步。`claim` 是这个节点上挂着的理由说的范围。
    fn inner(&mut self, e: &Expr, claim: Option<(i128, i128)>) -> R<(Abs, Cost)> {
        Ok(match &e.kind {
            ExprKind::Int(v) => (Abs::Int(Range::one(*v)), Cost::default()),
            ExprKind::Str(s) => (Abs::Str(Text { root: None, max: s.len() as u64 }), Cost::default()),
            ExprKind::Bool(_) => (Abs::Plain, Cost::default()),
            ExprKind::Break | ExprKind::Continue => (Abs::Nothing, Cost::default()),
            ExprKind::Local(id) => (self.read(*id), Cost::default()),
            ExprKind::Call(func, args) => self.call(*func, args, e)?,
            ExprKind::Invoke(k, args) => self.invoke(*k, args, e)?,
            ExprKind::Make(variant, args) => {
                let (mut vals, cost) = self.all(args)?;
                let one = vals.pop().unwrap_or(Abs::Nothing);
                let abs = match variant {
                    Variant::Some => Abs::Opt(Box::new(one)),
                    Variant::None => Abs::Opt(Box::new(Abs::Nothing)),
                    Variant::Ok => Abs::Res(Box::new(one), Box::new(Abs::Nothing)),
                    Variant::Err => Abs::Res(Box::new(Abs::Nothing), Box::new(one)),
                    Variant::FsNotFound | Variant::FsDenied | Variant::FsTooBig | Variant::FsNotFile | Variant::FsOther => Abs::Plain,
                };
                (abs, cost)
            }
            ExprKind::Field(inner, field) => {
                let (_, cost) = self.expr(inner)?;
                let abs = match field {
                    Field::ListenerPort => Abs::Int(Range { lo: 0, hi: MAX_PORT }),
                    Field::ProcPid => Abs::Int(Range { lo: 0, hi: MAX_PID }),
                    Field::ListenerProcess | Field::ProcName => Abs::Str(Text { root: None, max: MAX_NAME }),
                };
                (abs, cost)
            }
            ExprKind::Unary(op, inner) => {
                let (abs, cost) = self.expr(inner)?;
                let abs = match op {
                    UnOp::Not => Abs::Plain,
                    UnOp::Neg => {
                        let r = Self::range_of(&abs);
                        // 最小的那个负数取反，正数里装不下。
                        let flip = |r: Range, claim| fits(clamp((-i128::from(r.hi), -i128::from(r.lo)), claim));
                        let mut out = flip(r, claim);
                        if out.is_none() && self.seeking() {
                            out = flip(r, self.reclaim(e, (-i128::from(r.hi), -i128::from(r.lo)))?);
                        }
                        Abs::Int(match out {
                            Some(out) => out,
                            None => self.fail(e.at, OVERFLOW, OVERFLOW_HINT, Range::FULL)?,
                        })
                    }
                };
                (abs, cost)
            }
            ExprKind::Binary(op @ (BinOp::And | BinOp::Or), a, b) => {
                // 右边只在左边是真（`&&`）或假（`||`）的时候才算：算右边的时候，左边说的就是已知的。
                // 账照两边都算了来记。
                let (_, mut cost) = self.expr(a)?;
                let undo = self.mark();
                self.assume(a, *op == BinOp::And);
                let (_, c) = self.expr(b)?;
                self.restore(undo);
                cost.add(&c);
                (Abs::Plain, cost)
            }
            ExprKind::Binary(op, a, b) => {
                let (x, mut cost) = self.expr(a)?;
                let (y, c) = self.expr(b)?;
                cost.add(&c);
                let abs = match op {
                    BinOp::Or | BinOp::And | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => Abs::Plain,
                    BinOp::Eq | BinOp::Ne => {
                        // 比两段文字要把它们扫一遍。
                        if let (Abs::Str(s), Abs::Str(t)) = (&x, &y) {
                            cost.add(&self.scan(&[*s, *t]));
                        }
                        Abs::Plain
                    }
                    BinOp::BitOr | BinOp::BitAnd | BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => Abs::Int(self.arith(*op, Self::range_of(&x), Self::range_of(&y), (e, a, b), claim)?),
                };
                (abs, cost)
            }
            ExprKind::Tuple(items) => {
                let (vals, cost) = self.all(items)?;
                (if vals.is_empty() { Abs::Plain } else { Abs::Tuple(vals) }, cost)
            }
            ExprKind::Array(items) => {
                let (vals, cost) = self.all(items)?;
                let len = Range::one(vals.len() as i64);
                let item = vals.into_iter().try_fold(Abs::Nothing, join);
                let item = match (item, &e.ty) {
                    (Some(item), _) => item,
                    (None, Ty::Array(t, _)) => self.top(t),
                    (None, _) => Abs::Plain,
                };
                (Abs::Arr(Box::new(item), len), cost)
            }
            ExprKind::Index(id, index) => {
                let (i, cost) = self.expr(index)?;
                let item = match self.read(*id) {
                    Abs::Arr(item, len) => {
                        self.within(e, *id, index, Self::range_of(&i), len)?;
                        *item
                    }
                    // 这个数组不会有值：这里走不到。
                    Abs::Nothing => Abs::Nothing,
                    _ => {
                        self.within(e, *id, index, Self::range_of(&i), Range { lo: 0, hi: i64::from(MAX_ARRAY) })?;
                        self.top(&e.ty)
                    }
                };
                (item, cost)
            }
            ExprKind::Block(b) => self.block(b)?,
            ExprKind::If(cond, then, other) => {
                let (_, mut cost) = self.expr(cond)?;
                let undo = self.mark();
                self.assume(cond, true);
                let (a, then_cost) = self.block(then)?;
                self.restore(undo);
                let (b, other_cost) = match other {
                    Some(other) => {
                        self.assume(cond, false);
                        let out = self.expr(other)?;
                        self.restore(undo);
                        out
                    }
                    None => (Abs::Plain, Cost::default()),
                };
                // 两个分支只走一个：账取贵的那个。
                cost.add(&then_cost.max(other_cost));
                (join(a, b).unwrap_or_else(|| self.top(&e.ty)), cost)
            }
            ExprKind::Match(subject, arms) => {
                let (subject, mut cost) = self.expr(subject)?;
                let (mut out, mut worst) = (Some(Abs::Nothing), Cost::default());
                for arm in arms {
                    // 每一支的模式和条件都当作试过；分支体只走一个，取最贵的。
                    cost.add_fixed(pat_cost(&arm.pat));
                    let (roots, undo) = (self.roots.len(), self.mark());
                    self.bind(&arm.pat, Some(&subject));
                    let mut guard = Cost::default();
                    if let Some(g) = &arm.guard {
                        guard = self.expr(g)?.1;
                        self.assume(g, true);
                    }
                    let (mut abs, mut body) = self.expr(&arm.body)?;
                    self.restore(undo);
                    self.leave(roots, &mut [&mut guard, &mut body], &mut abs);
                    cost.add(&guard);
                    worst = worst.max(body);
                    out = out.and_then(|o| join(o, abs));
                }
                cost.add(&worst);
                (out.unwrap_or_else(|| self.top(&e.ty)), cost)
            }
            ExprKind::Return(inner) => {
                let (abs, cost) = self.expr(inner)?;
                // 在函数里：这也是函数可能交出来的值。
                if let Some(slot) = self.returned.pop() {
                    let all = match slot {
                        Some(earlier) => join(earlier, abs).unwrap_or_else(|| self.top(&inner.ty)),
                        None => abs,
                    };
                    self.returned.push(Some(all));
                }
                (Abs::Nothing, cost)
            }
        })
    }

    /// 调用程序自己定义的函数：拿这一次的参数，把函数体走一遍。
    fn invoke(&mut self, k: u32, args: &[Expr], e: &Expr) -> R<(Abs, Cost)> {
        let (vals, mut cost) = self.all(args)?;
        let program = self.program;
        let (Some(func), Some(start)) = (program.funcs.get(k as usize), self.starts.get(k as usize).copied()) else { return Ok((self.top(&e.ty), cost)) };
        let summaries = self.summaries;
        if let (Some(contract), Some(Some(summary))) = (&func.contract, summaries.get(k as usize)) {
            let (abs, inside) = self.by_contract(func, start, contract, summary, &vals, (e, args))?;
            cost.add(&inside);
            return Ok((abs, cost));
        }
        let mark = self.roots.len();
        // 参数拿到值。传进来的文字要是从调用方的某个变量里切出来的，账还是记在那个变量头上；不是的话，参数自己当根。
        for (i, abs) in vals.into_iter().take(func.params as usize).enumerate() {
            self.set(start.saturating_add(i as LocalId), abs);
        }
        // 函数体里看不到调用方知道的关系：它里面的理由是各处调用共用的。
        let base = std::mem::replace(&mut self.base, self.known.len());
        self.returned.push(None);
        let body = self.block(&func.body);
        self.known.truncate(self.base);
        self.base = base;
        let early = self.returned.pop().flatten();
        let (tail, mut inside) = match body {
            Ok(done) => done,
            Err(diag) => return Err(diag.via(span(e.at))),
        };
        let mut abs = match early {
            Some(early) => join(tail, early).unwrap_or_else(|| self.top(&func.ret)),
            None => tail,
        };
        self.leave(mark, &mut [&mut inside], &mut abs);
        // 函数自己的变量都不在了：交出来的值里不能再提它们（`return` 交出来的值没有经过块的结尾，这里一起收拾）。
        let own = start..start.saturating_add(func.locals);
        strip_if(&mut abs, &|r| own.contains(&r));
        cost.add(&inside);
        Ok((abs, cost))
    }

    /// `array[index]` 不会越界：下标不是负数，而且比数组的长度小。
    /// `e` 是整个式子（说“比长度小”的理由挂在它上面），`i` 是下标的范围，`len` 是数组长度的范围。
    fn within(&self, e: &Expr, array: LocalId, index: &Expr, mut i: Range, len: Range) -> R<()> {
        let name = self.program.locals.get(array as usize).map_or("?", |l| l.name.as_str());
        if i.lo < 0 {
            i = self.tighten(index, i)?;
        }
        if i.lo < 0 {
            return self.fail(index.at, "下标可能是负数", "下标从 0 数起。先判断再取：if i >= 0 { … }；从文件里解析出来的数要先限制住范围", ());
        }
        // 光看范围：下标最大的时候，也比数组最短的时候小。
        let by_range = i.hi < len.lo;
        // 不然要有理由：下标 − 长度 + 1 ≤ 0。
        let form = lin(self.program, index).and_then(|f| f.plus(&Lin::var(array), -1)).and_then(|f| f.shift(1));
        if !self.proved(e, What::Index, form.as_ref(), !by_range)? && !by_range {
            let hint = match index.kind {
                ExprKind::Int(n) => format!("先看数组够不够长再取：if {name}.len() > {n} {{ … {name}[{n}] … }}；在循环里可以写 if {name}.len() <= {n} {{ continue; }}"),
                _ => format!("先判断再取：if i < {name}.len() {{ … {name}[i] … }}（i 是下标）；或者用 for i in 0..{name}.len() 来走"),
            };
            // 怎么都够不着的：不是“可能”，是一定。
            if len.hi <= i.lo {
                let has = if len.lo == len.hi { format!("只有 {} 个成员", len.hi) } else { format!("最多 {} 个成员", len.hi) };
                return self.fail(index.at, &format!("下标超出了数组 `{name}` 的长度：它{has}，下标最大到 {}", len.hi - 1), "下标从 0 数起：有 n 个成员的数组，最后一个是 [n - 1]", ());
            }
            let most = match len.lo {
                0 => "它可能一个成员都没有".to_string(),
                n if n == len.hi => format!("它只有 {n} 个成员"),
                n => format!("只知道它至少有 {n} 个成员"),
            };
            return self.fail(index.at, &format!("下标可能超出数组 `{name}` 的长度：{most}"), &hint, ());
        }
        Ok(())
    }

    fn all(&mut self, items: &[Expr]) -> R<(Vec<Abs>, Cost)> {
        let (mut vals, mut cost) = (Vec::with_capacity(items.len()), Cost::default());
        for item in items {
            let (abs, c) = self.expr(item)?;
            cost.add(&c);
            vals.push(abs);
        }
        Ok((vals, cost))
    }

    fn call(&mut self, func: Func, args: &[Expr], e: &Expr) -> R<(Abs, Cost)> {
        let (vals, mut cost) = self.all(args)?;
        if func.needs().is_some() {
            cost.add_fixed(u128::from(SYSTEM) * NODE);
        }
        // 接收者（或者第一个参数）是文字的话，它是什么样。
        let recv = vals.first().and_then(|v| self.text_of(v)).unwrap_or(Text { root: None, max: 0 });
        if func.scans() && !matches!(func, Func::SeqNth | Func::SeqCollect) {
            let texts: Vec<Text> = vals.iter().filter(|v| matches!(v, Abs::Str(_))).filter_map(|v| self.text_of(v)).collect();
            cost.add(&self.scan(&texts));
        }
        let abs = match func {
            Func::FsRead | Func::FsReadDir => {
                const HINT: &str = "比如 max: 256K。一次最多读多少是预算的一部分，要一眼看得出来";
                let max = match args.get(1) {
                    Some(Expr { kind: ExprKind::Int(n), .. }) if *n > 0 => *n as u64,
                    Some(Expr { kind: ExprKind::Int(_), at, .. }) => self.fail(*at, "`max:` 要大于 0", "max: 是这一次最多读多少字节，比如 max: 64K", 1)?,
                    other => self.fail(other.map_or(e.at, |a| a.at), "`max:` 后面只能直接写一个数字", HINT, self.longest)?,
                };
                // 读进来的内容活到检查结束：在循环里读，转几圈就占几份。
                self.bytes = self.bytes.saturating_add(u128::from(max).saturating_mul(self.times));
                cost.add_fixed(ROUND + u128::from(max));
                let text = Text { root: None, max };
                let content = Abs::Res(Box::new(Abs::Str(text)), Box::new(Abs::Plain));
                if func == Func::FsRead {
                    content
                } else {
                    // `max:` 管的是所有文件加起来；每个文件另收一次碰系统的钱。
                    cost.add_fixed(u128::from(MAX_FILES * SYSTEM) * NODE);
                    let name = Abs::Str(Text { root: None, max: MAX_FILE_NAME });
                    Abs::Res(Box::new(Abs::Seq(Box::new(Abs::Tuple(vec![name, content])), Count { max: MAX_FILES, text: Some(text) })), Box::new(Abs::Plain))
                }
            }
            Func::FsMode => Abs::Res(Box::new(Abs::Int(Range { lo: 0, hi: MAX_MODE })), Box::new(Abs::Plain)),
            Func::HostListeners => Abs::Seq(Box::new(Abs::Plain), Count { max: MAX_LISTENERS, text: None }),
            Func::HostProcs => Abs::Seq(Box::new(Abs::Plain), Count { max: MAX_PROCS, text: None }),
            // 改了的话一份回执，没改的话没有；或者为什么改不了。
            Func::FsTighten | Func::FsDemote => Abs::Res(Box::new(Abs::Opt(Box::new(Abs::Plain))), Box::new(Abs::Plain)),
            Func::FsExists | Func::FindingPass | Func::FindingHit | Func::FindingSkipped | Func::OutcomeDone | Func::OutcomeNothing | Func::OutcomeFailed | Func::OutcomeReverted | Func::ChangeWith | Func::StrIsEmpty | Func::ListenerLoopback => Abs::Plain,
            Func::StrStartsWith | Func::StrEndsWith | Func::StrContains | Func::StrEqIgnoreCase => Abs::Plain,
            // 切出来的每一项都是原来那段文字的一部分；最多“长度 + 1”项（全是分隔符的时候）。
            Func::StrLines | Func::StrSplit => Abs::Seq(Box::new(Abs::Str(recv)), Count { max: recv.max.saturating_add(1), text: Some(recv) }),
            Func::StrTrim => Abs::Str(recv),
            Func::StrSplitOnce => Abs::Opt(Box::new(Abs::Tuple(vec![Abs::Str(recv), Abs::Str(recv)]))),
            Func::StrStripPrefix => Abs::Opt(Box::new(Abs::Str(recv))),
            // 文件里写的数字可以任意大。
            Func::StrParseInt => Abs::Opt(Box::new(Abs::Int(Range::FULL))),
            Func::SeqNth => match vals.into_iter().next() {
                Some(Abs::Seq(item, count)) => {
                    // 一串值是边走边切的：取第 n 项要从头切起。
                    cost.add(&self.scan(&count.text.into_iter().collect::<Vec<_>>()));
                    Abs::Opt(item)
                }
                Some(Abs::Nothing) => Abs::Nothing,
                _ => self.top(&e.ty),
            },
            Func::SeqCollect => {
                // 最多收几个，写在类型上（类型那一层核对过它和 `max:` 后面的数字是同一个）。
                let max = match &e.ty {
                    Ty::Option(inner) => match **inner {
                        Ty::Array(_, max) => u64::from(max),
                        _ => u64::from(MAX_ARRAY),
                    },
                    _ => u64::from(MAX_ARRAY),
                };
                match vals.into_iter().next() {
                    Some(Abs::Seq(item, count)) => {
                        // 和取第 n 项一样要从头切起；收进来的每一个成员另收一步。
                        cost.add(&self.scan(&count.text.into_iter().collect::<Vec<_>>()));
                        let most = count.max.min(max);
                        cost.add_fixed(NODE.saturating_mul(u128::from(most)));
                        Abs::Opt(Box::new(Abs::Arr(item, Range { lo: 0, hi: most as i64 })))
                    }
                    Some(Abs::Nothing) => Abs::Nothing,
                    _ => self.top(&e.ty),
                }
            }
            Func::ArrayLen => match vals.first() {
                Some(Abs::Arr(_, len)) => Abs::Int(*len),
                Some(Abs::Nothing) => Abs::Nothing,
                _ => Abs::Int(Range { lo: 0, hi: i64::from(MAX_ARRAY) }),
            },
        };
        Ok((abs, cost))
    }

    /// 两个范围里的数做一次运算，结果在什么范围里。会溢出、会除以零就报错。
    /// `e` 是整个式子，`a`、`b` 是它的两边；`claim` 是 `e` 上挂着的理由说的范围。
    fn arith(&self, op: BinOp, x: Range, y: Range, (e, a, b): (&Expr, &Expr, &Expr), claim: Option<(i128, i128)>) -> R<Range> {
        let settle = |x: Range, y: Range, claim| Self::raw(op, x, y).and_then(|wide| fits(clamp(wide, claim)).ok_or(Trouble::Wide));
        let mut trouble = match settle(x, y, claim) {
            Ok(range) => return Ok(range),
            Err(trouble) => trouble,
        };
        if self.seeking() {
            // 先在这个式子自己身上找理由：它要是个一次式子，变量之间的关系可能正好说明它没有那么宽。
            let mut claim = claim;
            if let Ok(wide) = Self::raw(op, x, y) {
                claim = self.reclaim(e, wide)?;
            }
            // 不行再去收窄两边。
            let found = match settle(x, y, claim) {
                Ok(range) => Ok(range),
                Err(_) => settle(self.tighten(a, x)?, self.tighten(b, y)?, claim),
            };
            match found {
                Ok(range) => return Ok(range),
                Err(still) => trouble = still,
            }
        }
        match trouble {
            Trouble::Zero => self.fail(b.at, "除数可能是 0", "先判断再除：if n > 0 { … / n }；或者直接除以一个写明的数字", Range::FULL),
            Trouble::Wide => self.fail(e.at, OVERFLOW, OVERFLOW_HINT, Range::FULL),
        }
    }

    /// 不管装不装得下，先算出结果在什么范围里。
    fn raw(op: BinOp, x: Range, y: Range) -> Result<(i128, i128), Trouble> {
        let (xl, xh, yl, yh) = (i128::from(x.lo), i128::from(x.hi), i128::from(y.lo), i128::from(y.hi));
        let (min, max) = (i128::from(i64::MIN), i128::from(i64::MAX));
        let corners = |f: fn(i128, i128) -> i128| {
            let all = [f(xl, yl), f(xl, yh), f(xh, yl), f(xh, yh)];
            (all.into_iter().min().unwrap_or(min), all.into_iter().max().unwrap_or(max))
        };
        Ok(match op {
            BinOp::Add => (xl + yl, xh + yh),
            BinOp::Sub => (xl - yh, xh - yl),
            BinOp::Mul => corners(|a, b| a * b),
            // 位运算不会溢出。两边都不是负数时结果也不是负数：& 不会比任何一边大，| 不会超出两边用到的位。
            BinOp::BitAnd if xl >= 0 && yl >= 0 => (0, xh.min(yh)),
            BinOp::BitAnd if xl >= 0 => (0, xh),
            BinOp::BitAnd if yl >= 0 => (0, yh),
            BinOp::BitOr if xl >= 0 && yl >= 0 => (0, (xh.max(yh) as u128 + 1).next_power_of_two() as i128 - 1),
            BinOp::BitAnd | BinOp::BitOr => (min, max),
            BinOp::Div | BinOp::Rem => {
                if yl <= 0 && yh >= 0 {
                    return Err(Trouble::Zero);
                }
                // 最小的那个负数除以 -1，结果装不下。
                if xl == min && yl <= -1 && yh >= -1 {
                    return Err(Trouble::Wide);
                }
                if op == BinOp::Div {
                    corners(|a, b| a / b)
                } else {
                    // 余数的绝对值比除数小，符号跟着被除数。
                    let m = yl.abs().max(yh.abs()) - 1;
                    (if xl < 0 { -m } else { 0 }, if xh > 0 { m } else { 0 })
                }
            }
            BinOp::Or | BinOp::And | BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => (min, max),
        })
    }

    /// 接下来的代码里 `cond` 是真（或假）：把能由它收窄的整数变量收窄。只管不可变的变量（或者数组变量的 `.len()`）和写明的数字比大小。
    fn assume(&mut self, cond: &Expr, truth: bool) {
        let mut facts = Vec::new();
        self.facts(cond, truth, &mut facts);
        for (id, range) in facts {
            // 和已经知道的范围没有重叠：这段代码走不到，不用管。
            let narrowed = match self.vals.get(id as usize) {
                Some(Some(Abs::Int(now))) => now.meet(range).map(Abs::Int),
                // 说的是数组的长度。
                Some(Some(Abs::Arr(item, now))) => now.meet(range).map(|len| Abs::Arr(item.clone(), len)),
                _ => None,
            };
            let Some(narrowed) = narrowed else { continue };
            let old = self.vals[id as usize].replace(narrowed);
            self.undo.push((id, old));
        }
        if self.notes.active() {
            self.learn(cond, truth);
        }
    }

    /// 现在收窄了几个变量、知道了几条关系：出了这一段，退回到这里。
    fn mark(&self) -> (usize, usize) {
        (self.undo.len(), self.known.len())
    }

    fn restore(&mut self, (undo, known): (usize, usize)) {
        while self.undo.len() > undo {
            if let Some((id, old)) = self.undo.pop() {
                self.vals[id as usize] = old;
            }
        }
        self.known.truncate(known);
    }

    fn facts(&self, cond: &Expr, truth: bool, out: &mut Vec<(LocalId, Range)>) {
        match &cond.kind {
            ExprKind::Unary(UnOp::Not, inner) => self.facts(inner, !truth, out),
            // “a 且 b”是真：两个都是真。“a 或 b”是假：两个都是假。另外两种情况说不出哪个成立。
            ExprKind::Binary(BinOp::And, a, b) if truth => {
                self.facts(a, true, out);
                self.facts(b, true, out);
            }
            ExprKind::Binary(BinOp::Or, a, b) if !truth => {
                self.facts(a, false, out);
                self.facts(b, false, out);
            }
            ExprKind::Binary(op, a, b) => {
                // 统一成“变量 op 数字”。数字在左边时把比较反过来：3 < x 就是 x > 3。
                let (id, c, op) = match (subject(a), self.constant(b), subject(b), self.constant(a)) {
                    (Some(id), Some(c), _, _) => (id, c, *op),
                    (_, _, Some(id), Some(c)) => (id, c, flip(*op)),
                    _ => return,
                };
                let range = match if truth { op } else { negate(op) } {
                    BinOp::Lt => c.checked_sub(1).map(|hi| Range { lo: i64::MIN, hi }),
                    BinOp::Le => Some(Range { lo: i64::MIN, hi: c }),
                    BinOp::Gt => c.checked_add(1).map(|lo| Range { lo, hi: i64::MAX }),
                    BinOp::Ge => Some(Range { lo: c, hi: i64::MAX }),
                    BinOp::Eq => Some(Range::one(c)),
                    _ => None,
                };
                out.extend(range.map(|r| (id, r)));
            }
            _ => {}
        }
    }

    /// 一眼看得出是哪个数的表达式：写明的数字，或者值已经确定的不可变变量。
    fn constant(&self, e: &Expr) -> Option<i64> {
        match &e.kind {
            ExprKind::Int(v) => Some(*v),
            ExprKind::Unary(UnOp::Neg, inner) => match inner.kind {
                ExprKind::Int(v) => v.checked_neg(),
                _ => None,
            },
            ExprKind::Local(id) => match self.vals.get(*id as usize) {
                Some(Some(Abs::Int(r))) if r.lo == r.hi => Some(r.lo),
                _ => None,
            },
            _ => None,
        }
    }
}

/// 比大小的一边说的是哪个变量：变量自己，或者数组变量的 `.len()`（那就是在说它的长度）。
fn subject(e: &Expr) -> Option<LocalId> {
    match &e.kind {
        ExprKind::Local(id) => Some(*id),
        ExprKind::Call(Func::ArrayLen, args) => match args.as_slice() {
            [Expr { kind: ExprKind::Local(id), .. }] => Some(*id),
            _ => None,
        },
        _ => None,
    }
}

const OVERFLOW: &str = "这里可能算出超出 Int 范围的数";
const OVERFLOW_HINT: &str = "Int 是 64 位整数，算术不能溢出。从文件里解析出来的数字可以任意大：先用 if 把它限制在一个范围里再算，比如 if n >= 0 && n < 1_000_000 { … }。可变的变量只有 += 和 -= 这样的累加算得出范围，别的算法请把结果放进一个新的 let 变量";

/// 一个范围念出来。
fn describe(r: Range) -> String {
    match (r.lo, r.hi) {
        (i64::MIN, i64::MAX) => "任何数".to_string(),
        (i64::MIN, hi) => format!("不超过 {hi} 的数"),
        (lo, i64::MAX) => format!("不小于 {lo} 的数"),
        (lo, hi) if lo == hi => format!(" {lo}"),
        (lo, hi) => format!(" {lo} 到 {hi} 之间的数"),
    }
}

/// “`name` 在这个范围里”写成程序里的条件。什么都没限制就写不出来。
fn condition(name: &str, r: Range) -> Option<String> {
    match (r.lo, r.hi) {
        (i64::MIN, i64::MAX) => None,
        (i64::MIN, hi) => Some(format!("{name} <= {hi}")),
        (lo, i64::MAX) => Some(format!("{name} >= {lo}")),
        (lo, hi) if lo == hi => Some(format!("{name} == {lo}")),
        (lo, hi) => Some(format!("{name} >= {lo} && {name} <= {hi}")),
    }
}

/// 对值里的每一段文字做一件事。
fn texts(abs: &mut Abs, f: &mut dyn FnMut(&mut Text)) {
    match abs {
        Abs::Nothing | Abs::Plain | Abs::Int(_) => {}
        Abs::Str(t) => f(t),
        Abs::Opt(x) | Abs::Arr(x, _) => texts(x, f),
        Abs::Res(x, e) => {
            texts(x, f);
            texts(e, f);
        }
        Abs::Tuple(items) => items.iter_mut().for_each(|i| texts(i, f)),
        Abs::Seq(x, count) => {
            texts(x, f);
            if let Some(t) = &mut count.text {
                f(t);
            }
        }
    }
}

/// 值里的每一段文字都不超过 `max` 字节。
fn cap(abs: &mut Abs, max: u64) {
    texts(abs, &mut |t| t.max = t.max.min(max));
}

/// 值里最长的那段文字最长多少；里面没有文字就是 `None`。
fn widest(abs: &Abs) -> Option<u64> {
    let mut most = None;
    texts(&mut abs.clone(), &mut |t| most = Some(most.map_or(t.max, |m: u64| m.max(t.max))));
    most
}

/// `c op x` 改写成 `x op' c`。
fn flip(op: BinOp) -> BinOp {
    match op {
        BinOp::Lt => BinOp::Gt,
        BinOp::Le => BinOp::Ge,
        BinOp::Gt => BinOp::Lt,
        BinOp::Ge => BinOp::Le,
        other => other,
    }
}

/// `x op c` 不成立，就是 `x op' c` 成立。
fn negate(op: BinOp) -> BinOp {
    match op {
        BinOp::Lt => BinOp::Ge,
        BinOp::Le => BinOp::Gt,
        BinOp::Gt => BinOp::Le,
        BinOp::Ge => BinOp::Lt,
        BinOp::Eq => BinOp::Ne,
        BinOp::Ne => BinOp::Eq,
        other => other,
    }
}

/// 遍历一个目录时，文件的内容落在哪个变量里：`for (name, text) in …` 是 `text`，`for file in …` 是 `file`。
fn holder(pat: &Pat) -> Option<LocalId> {
    match pat {
        Pat::Bind(id) => Some(*id),
        Pat::Tuple(subs) => match subs.last() {
            Some(Pat::Bind(id)) => Some(*id),
            _ => None,
        },
        _ => None,
    }
}

/// 拿一个值去对这个模式最多要多少粒：每个模式节点一步，字符串另按长度收。
fn pat_cost(pat: &Pat) -> u128 {
    NODE.saturating_add(match pat {
        Pat::Str(s) if !s.is_empty() => ROUND + s.len() as u128,
        Pat::Variant(_, subs) | Pat::Tuple(subs) | Pat::Or(subs) => subs.iter().map(pat_cost).fold(0, u128::saturating_add),
        Pat::Wild | Pat::Bind(_) | Pat::Int(_) | Pat::Str(_) | Pat::Bool(_) => 0,
    })
}
