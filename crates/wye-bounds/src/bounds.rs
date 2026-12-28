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
//! 可变的整数变量本来不进关系。不算它们过不了的程序，[`prove`] 再试一次“算上”（`Program::moving`）：提到可变变量的关系
//! 到它下一次被赋值为止；进循环之前，提到“循环体里会被赋值的变量”的关系都作废。要把一条关系带进循环，靠不变式
//! （[`wye_core::ir::Invariant`]）：也是 [`prove`] 找，这里核对两件事——进循环时成立；转一圈以后还成立
//! （循环变量加 1，每个计数器这一圈最多加多少、减多少取最不利的，式子没有变大）。不变式只在正式的那一遍算数。
//!
//! 会停，靠的是三件事：语法里没有 `while`，函数不能调用自己（S1、S9）；每个 `for` 遍历的东西都有上界（这里核对）；
//! 标准库里没有不会停的函数。不崩溃，靠的是：没有 `unwrap`（S1、S2）；
//! 除数不会是 0、算术不会溢出、下标不会越界（这里核对）。
//!
//! 数组（S14）：值里记着它有几个成员（[`Abs::Arr`]）。`parts[i]` 要 `i` 不是负数、比长度小：
//! 光看范围看得出来就过（`if parts.len() < 7 { continue; }` 以后取 `parts[6]`）；不然靠关系——
//! 在一次式子里，放数组的变量就代表它的长度，所以 `for i in 0..parts.len()` 里的 `parts[i]` 有理由可找。
//!
//! 按字节看文字（S22）：`text[i]` 是第 `i` 个字节（0 到 255），`text` 只能是不可变的变量；在一次式子里这个变量就代表
//! 它里面的文字有多少字节（和数组一样）。文字可以是空的，所以光看范围从来看不出“够长”：每一处都要有理由，
//! 理由来自 `if i < text.len()`、`for i in 0..text.len()` 这样的关系。`text.len()` 的范围是 0 到这段文字最长多少；
//! `text.substr(start, len)` 越出去就是 `None`，不用理由，取出来的不比原来那段长、也不比 `len` 长。
//!
//! 缓冲区（S24）：放在可变变量里的数组，一开始是空的。里面放的是什么不记，取出来的只按类型说；记的只有“现在有几个成员”，
//! 它在一次式子里就是这个变量，范围一直是 0 到最多几个。所以 `xs.push(值);`（要看得出还没满）、`xs[i]`、`xs[i] = 值;`
//! （要看得出 `i` 比现在的长度小）每一处都要有理由。`push` 以后长度多了 1：记下的关系不作废，常数跟着挪一下（[`Cx::grow`]）；
//! 过分岔的时候各支挪得不一样多，出来取最松的那个样子（[`Cx::join`]）。用了缓冲区的程序总是算上可变的变量。

use wye_core::cost::{GRAIN, MAX_FILES, MAX_FILE_NAME, MAX_INPUT, MAX_LISTENERS, MAX_MODE, MAX_NAME, MAX_PID, MAX_PORT, MAX_PROCS, SYSTEM};
use std::collections::{BTreeMap, HashMap, HashSet};

use wye_core::ir::{At, BinOp, Block, Expr, ExprKind, FnContract, Function, Iter, Local, LocalId, Need, Pat, Program, Rel, Stmt, UnOp, What};
use wye_core::rules::{HELD, MAX_ARRAY};
use wye_core::stdlib::{Field, Func, Variant};
use wye_core::ty::Ty;
use wye_core::walk;
use wye_perms::card::size;
use wye_syntax::{Diag, Span};

use crate::form::Cost;
use crate::linear::{Wants, combine, lin, search, show, sup, worst, Banned, Drift, Inv, Lin, Notes, NEAR};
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

/// 进一个循环时，最多拿这么多条离得最近的关系试着当不变式。
const PROPOSALS: usize = 16;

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
///
/// 先照老办法找：关系里只有不可变的变量。这样过得了的程序，和以前一字不差。过不了，再试一次“算上可变的变量”
/// （`program.moving`），这一次还会找不变式；它走得更远的话，程序就换成那样的。
pub fn prove(program: &mut Program) -> R<()> {
    wye_syntax::stack::on_own_stack(|| {
        prove_on_this_stack(program);
        Ok(())
    })
}

pub fn prove_on_this_stack(program: &mut Program) {
    // 缓冲区的长度是个会变的数：用了它的程序只有“算上可变的变量”那一种写法，不用先试不算的。
    if program.uses_buffers() {
        program.moving = true;
    }
    if seek(program).is_ok() || program.moving {
        return;
    }
    let mut wider = program.clone();
    (wider.moving, wider.proofs) = (true, Vec::new());
    let found = seek(&mut wider);
    // 没找到理由的话，算不算可变变量没有两样：留着原来的。找到了却还是过不了：它卡住的地方更靠后，报那一处
    // ——除非卡在检查器自己找的东西上，那不是写程序的人该看的。
    let further = match &found {
        Ok(_) => true,
        Err(diag) => diag.hint.as_deref() != Some(PROOF_HINT),
    };
    if further && !wider.proofs.is_empty() {
        *program = wider;
    }
}

/// 来回找理由，找到不再有新的为止。给出最后照着理由核对的结果。
fn seek(program: &mut Program) -> R<Measured> {
    let (mut work, mut banned, mut wants) = (WORK, Banned::new(), Wants::new());
    for _ in 0..ROUNDS {
        let notes = Notes::seeking(program, work, &banned, &wants).map_err(|why| table(program, why))?;
        // 这一趟过不过不要紧：要的是路上找到的理由。带上它们再走一趟，前面卡住的地方可能就通了，能走到后面去。
        let done = run(program, &notes).and_then(|measured| all_used(program, &notes).map(|()| measured));
        work = notes.work.get();
        // 什么新的都没有：这一趟就是照着程序带着的理由核对的一趟。
        if !notes.harvest(program, &mut banned, &mut wants) {
            return done;
        }
    }
    measure_on_this_stack(program)
}

const PROOF_HINT: &str = "理由是检查器自己找出来、跟着程序走的，不是手写的。从源程序重新检查一遍";

fn table(program: &Program, why: &str) -> Diag {
    Diag::new(span(program.at), format!("程序带着的理由不成样子：{why}")).hint(PROOF_HINT)
}

/// 带着的理由每一条都要用上：没用上的，要么是挂错了地方，要么是多余的——一个程序只有一种写法。
fn all_used(program: &Program, notes: &Notes) -> R<()> {
    match notes.unused() {
        Some(_) => Err(Diag::new(span(program.at), "程序带着一条用不上的理由").hint(PROOF_HINT)),
        None if notes.idle() => Err(Diag::new(span(program.at), "程序带着一条用不上的不变式").hint(PROOF_HINT)),
        None => Ok(()),
    }
}

fn run(program: &Program, notes: &Notes) -> R<Measured> {
    let longest = longest(program);
    let summaries = summaries(program, notes, longest)?;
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
    // 模块不知道会被谁用：借来的缓冲区里放着的文字，当它可以有参数能写的那么长。
    let done = summaries(program, &notes, MAX_INPUT)?;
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
/// `anywhere` 是整个程序里最长的一段文字。
fn summaries(program: &Program, notes: &Notes, anywhere: u64) -> R<Vec<Option<Summary>>> {
    // 每个函数里（连同它一路调用下去的）写着的最长的一段文字。
    let mut written: Vec<u64> = Vec::with_capacity(program.funcs.len());
    for func in &program.funcs {
        let mut most = 0;
        walk::exprs_in(&func.body, &mut |e| match &e.kind {
            ExprKind::Str(s) => most = most.max(s.len() as u64),
            ExprKind::Invoke(k, _) => most = most.max(written.get(*k as usize).copied().unwrap_or(0)),
            _ => {}
        });
        // 调用自己的函数：次数用完以后交出的那个值里写着的文字也算。
        if let Some(recur) = &func.recur {
            walk::exprs_of(&recur.otherwise, &mut |e| {
                if let ExprKind::Str(s) = &e.kind {
                    most = most.max(s.len() as u64);
                }
            });
        }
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
                // 借来的缓冲区是个例外：里面放着的文字是别处放进去的，程序里哪一段都有可能。
                let start = program.starts().and_then(|s| s.get(k).copied()).unwrap_or(0);
                let borrows = (start..start.saturating_add(func.params)).any(|id| program.buffer(id).is_some_and(|(item, _)| item.has_text()));
                let floor = if borrows { written[k].max(anywhere) } else { written[k] };
                let longest = contract.needs.iter().fold(floor, |most, need| if let Need::Max(max) = need { most.max(*max) } else { most });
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
                    let note = match contract.needs.contains(&Need::Buffer) {
                        false => format!("函数 `{}` 带着契约，是单独核对的：参数只知道 max 和 requires 里写的，不看调用的地方给了什么", func.name),
                        true => format!("函数 `{}` 收一个缓冲区，是单独核对的：参数只知道 max 和 requires 里写的，缓冲区里现在有几个也不知道，不看调用的地方给了什么", func.name),
                    };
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

/// 正起着作用的一条不变式：是第几条，现在的样子（循环里是它自己；出了循环，循环变量换成了结尾）。
struct Held {
    k: u32,
    form: Lin,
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
struct Ring {
    rounds: u128,
    moved: BTreeMap<LocalId, Drift>,
    /// 上面那笔账里，有理由说明“第几条不变式过了那一句赋值还成立”的那些赋值占的部分：核对那一条不变式的时候不算它们。
    spared: BTreeMap<(u32, LocalId), Drift>,
    /// 这个循环的不变式挂在第几个表达式上。
    node: Option<u32>,
    /// 这个循环带着的不变式（第几条，循环里的样子）。
    entered: Vec<(u32, Lin)>,
}

/// 要写进程序里的式子：每个数都得装得进 64 位，里面至少有一个变量。
fn small(f: &Lin) -> bool {
    !f.terms.is_empty() && i64::try_from(f.k).is_ok() && f.terms.iter().all(|(_, c)| i64::try_from(*c).is_ok())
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
    /// 和 `known` 一一对应：这一条还算不算数。提到的变量后来被赋了值就不算了；位置留着，理由里的编号不跟着变。
    dead: Vec<bool>,
    /// 现在这一段代码（函数体或者程序体）的关系从第几条开始。理由里说的“第几条”从这里数起：
    /// 函数体里的理由各处调用共用一份，所以看不到调用方知道什么。
    base: usize,
    /// 正起着作用的不变式。和关系一样，出了那一段代码就扔掉；理由按“第几条不变式”来指。
    held: Vec<Held>,
    held_base: usize,
    /// `held` 里哪一条算不算数变过（第几个，变之前作废没有），按先后记着：分岔的地方靠它把各支对起来。
    flips: Vec<(usize, bool)>,
    /// 每一条不变式最近一次放在 `held` 的第几个（用的时候再认是不是它）。
    place: HashMap<u32, usize>,
    /// 每个可变变量：哪些地方的关系提到了它（`true` 是 `held` 里的第几个，`false` 是 `known` 里的第几条）。
    /// 只管往里记，出了作用域的不清；作废的时候再认那个位置上还是不是提到它的关系。
    mentions: Vec<Vec<(bool, usize)>>,
    /// 跟着缓冲区的 `push` 挪过常数的关系（`known` 的第几条，挪之前的常数），按先后记着：分岔的地方靠它把各支对起来。
    /// 那条关系出了作用域，这里的也跟着去掉。
    shifts: Vec<(usize, i128)>,
    /// 变量现在看不看得见，和看得见的有哪些（出了作用域的从后面去掉）。
    here: Vec<bool>,
    scope: Vec<LocalId>,
    /// 正在走的各层循环；现在这个函数体是从第几层开始的。
    rings: Vec<Ring>,
    rings_base: usize,
    /// 正式的一遍里，`x = x + d` 的那个 `d` 算出来在什么范围里：盯着的是哪个表达式，看到了什么。
    watch: Option<*const Expr>,
    caught: Option<Range>,
    /// 这是第几遍（预跑时量到的东西记在这个号下面）。
    stamp: u64,
    /// 正在单独核对的是第几个函数，和它可能交出来的值是哪几个表达式。只有写了 `ensures` 的才有。
    promising: Option<usize>,
    leaves: HashSet<*const Expr>,
    /// 正在单独核对的函数会调用自己的话：它是第几个，和它函数体里调用自己的那一处照什么算——
    /// 账只有“算次数用完以后交出的那个值”的那几步（函数体的账在外面乘次数的时候算），交出来的值只知道类型和 `ensures`。
    inside: Option<(usize, Summary)>,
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
        Cx { program, quiet, longest, vals: vec![None; n], ranges, seen: vec![Seen::default(); n], root_max: vec![0; n], roots: Vec::new(), undo: Vec::new(), times: 1, bytes: 0, starts: program.starts().unwrap_or_default(), returned: Vec::new(), summaries, notes, known: Vec::new(), dead: Vec::new(), base: 0, held: Vec::new(), held_base: 0, flips: Vec::new(), place: HashMap::new(), mentions: vec![Vec::new(); n], shifts: Vec::new(), here: vec![false; n], scope: Vec::new(), rings: Vec::new(), rings_base: 0, watch: None, caught: None, stamp: notes.stamp(), promising: None, leaves: HashSet::new(), inside: None }
    }

    /// 是不是在找理由：只在正式的那一遍找。
    fn seeking(&self) -> bool {
        self.notes.seek && !self.quiet
    }

    /// 不可变的 `Int` 变量现在在什么范围里；放数组的变量，是它的长度在什么范围里；不可变的变量里放着文字，是它的字节数在什么范围里；
    /// 可变的 `Int` 变量，是它在整个程序里的范围；缓冲区，是它的长度：0 到最多几个；
    /// 别的什么都不知道。
    fn range_now(&self, id: LocalId) -> (i64, i64) {
        match self.vals.get(id as usize) {
            Some(Some(Abs::Int(r) | Abs::Arr(_, r))) => (r.lo, r.hi),
            // 不可变的变量里放着文字：说的是它有多少字节。
            Some(Some(Abs::Str(t))) if self.program.locals.get(id as usize).is_some_and(|l| !l.mutable) => (0, length(t.max)),
            _ => match (self.program.locals.get(id as usize), self.ranges.get(id as usize)) {
                (Some(Local { mutable: true, ty: Ty::Array(_, max), .. }), _) => (0, i64::from(*max)),
                (Some(l), Some(r)) if l.mutable && l.ty == Ty::Int => (r.lo, r.hi),
                _ => (i64::MIN, i64::MAX),
            },
        }
    }

    /// 记下一条关系。算不出来的、里面一个变量都没有的不记。
    fn know(&mut self, fact: Option<Lin>) {
        if let Some(fact) = fact.filter(|f| !f.terms.is_empty()) {
            self.mention(false, self.known.len(), &fact);
            self.known.push(fact);
            self.dead.push(false);
        }
    }

    /// 这条关系提到了哪些可变的变量，记下来：它们被赋值的时候好找到它。
    fn mention(&mut self, held: bool, at: usize, form: &Lin) {
        let program = self.program;
        for (id, _) in &form.terms {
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
                if self.known.get(at).is_some_and(|f| f.coef(id) != 0) {
                    self.dead[at] = true;
                }
            } else if self.held.get(at).is_some_and(|h| h.form.coef(id) != 0) {
                self.turn(at, true);
                // 不变式以后也许重新起作用（见 [`Cx::keep`]），到时候还得找得到它。
                stay.push((true, at));
            }
        }
        stay.sort_unstable();
        stay.dedup();
        self.mentions[id as usize] = stay;
    }

    /// 缓冲区 `id` 多了一个成员：它的长度加了 1。提到它的不变式和别的赋值一样先作废（有理由说明“过了这一句还成立”的再恢复）。
    /// 记下的关系不用作废：原来说“长度”的，现在说的是“长度 − 1”——常数减去它的系数，接着算数。
    /// 挪过的记一笔，分岔的地方靠它把各支对起来（见 [`Cx::arm`]、[`Cx::join`]）。
    fn grow(&mut self, id: LocalId) {
        let Some(mut places) = self.mentions.get_mut(id as usize).map(std::mem::take) else { return };
        // 同一条关系只挪一次；那个位置上现在也许已经是别的关系了，提到这个变量的才算。
        places.sort_unstable();
        places.dedup();
        places.retain(|(held, at)| match held {
            true => self.held.get(*at).is_some_and(|h| h.form.coef(id) != 0),
            false => self.known.get(*at).is_some_and(|f| f.coef(id) != 0),
        });
        for &(held, at) in &places {
            if held {
                self.turn(at, true);
            } else if !self.dead[at] {
                let was = self.known[at].k;
                match was.checked_sub(self.known[at].coef(id)) {
                    Some(k) => {
                        self.shifts.push((at, was));
                        self.known[at].k = k;
                    }
                    // 数大得装不下：这一条不要了。
                    None => self.dead[at] = true,
                }
            }
        }
        self.mentions[id as usize] = places;
    }

    /// 参数 `e` 是一个借出去的缓冲区的话：调用回来，它只会变长，变长了多少不知道（函数能往里加、能改成员，不能往外拿）。
    /// 所以长度前面的系数是负的那些关系、不变式（说的是“至少有多少个”）接着算数；系数是正的（说的是“最多有多少个”）作废。
    /// 外面各层循环记一笔：这一句让它多了 0 到最多几个。
    fn lent(&mut self, e: &Expr) {
        let ExprKind::Lend(id) = e.kind else { return };
        let Some((_, max)) = self.program.buffer(id) else { return };
        let mut times: u128 = 1;
        for ring in self.rings[self.rings_base..].iter_mut().rev() {
            ring.moved.entry(id).or_default().more(Some((0, i128::from(max))), i128::try_from(times).unwrap_or(i128::MAX));
            times = times.saturating_mul(ring.rounds);
        }
        for (held, at) in self.mentions.get(id as usize).cloned().unwrap_or_default() {
            // 那个位置上现在也许已经是别的关系了：看它现在的系数。
            if held {
                if self.held.get(at).is_some_and(|h| h.form.coef(id) > 0) {
                    self.turn(at, true);
                }
            } else if self.known.get(at).is_some_and(|f| f.coef(id) > 0) {
                self.dead[at] = true;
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
                fact.k = was;
                self.dead[at] = true;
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
    /// 这样出了里面的花括号它还在，出了分岔由 [`Cx::join`] 定它算不算数。
    fn revive(&mut self, k: u32, form: Lin) {
        let at = self.place.get(&k).copied().filter(|at| *at >= self.held_base && self.held.get(*at).is_some_and(|h| h.k == k && h.form == form));
        match at {
            Some(at) => self.turn(at, false),
            None => self.hold(k, form),
        }
    }

    /// 到了分岔的地方。要在 [`Cx::mark`] 的同一个时候叫。
    fn fork(&self) -> Fork {
        Fork { from: self.flips.len(), limit: self.held.len(), seen: BTreeMap::new(), live: 0, shifts: self.shifts.len(), grown: BTreeMap::new() }
    }

    /// 一支走完了（已经退回到分岔时的 [`Cx::mark`]）。`leaves`：这一支走不到头（一定会离开）。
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
                let slot = fork.grown.entry(at).or_insert((fact.k, 0));
                slot.0 = slot.0.min(fact.k);
                slot.1 += 1;
            }
            fact.k = was;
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
            let k = if touched < fork.live { low.min(fact.k) } else { low };
            if k != fact.k {
                self.shifts.push((at, fact.k));
                fact.k = k;
            }
        }
    }

    /// 一段不一定会走、也说不清走几遍的代码（循环体、条件里有赋值的 `match` 的一支）走完了：
    /// 里面动过的不变式（进去和出来不一样的，或者在分岔外面动过的），出来一律作废。`from`、`limit` 是进去之前 `flips` 记到第几笔、`held` 里有几条。
    fn shut(&mut self, from: usize, limit: usize) {
        let touched: Vec<usize> = self.flips.iter().skip(from).map(|(at, _)| *at).filter(|at| *at < limit).collect();
        touched.into_iter().for_each(|at| self.turn(at, true));
    }

    /// 理由里说的那一条：编号最高位是 0 的，是这一段代码里记下的第几条关系；是 1 的，是第几条不变式，
    /// 它得正起着作用。作废了的、出了作用域的、别的函数体里的，都不算。
    fn fact(&self, tag: u32) -> Option<&Lin> {
        if tag & HELD == 0 {
            let at = self.base.checked_add(tag as usize)?;
            return self.known.get(at).filter(|_| !self.dead[at]);
        }
        let k = tag & !HELD;
        let at = *self.place.get(&k)?;
        self.held.get(at).filter(|h| h.k == k && !h.dead && at >= self.held_base).map(|h| &h.form)
    }

    /// 一条不变式从这里起起作用。
    fn hold(&mut self, k: u32, form: Lin) {
        if form.terms.is_empty() {
            return;
        }
        let at = self.held.len();
        self.mention(true, at, &form);
        self.place.insert(k, at);
        self.held.push(Held { k, form, dead: false });
    }

    /// 式子 `f` 是照着 `among` 里某个表达式读出来的，读的是变量现在的值。这几个表达式里面要是给 `f` 提到的变量赋过值，
    /// 算那个表达式的时候它还是赋值以前的值，和现在对不上：这样的式子不能用。
    fn steady(&self, f: &Lin, among: &[Expr]) -> bool {
        let mut steady = true;
        if self.program.moving {
            among.iter().for_each(|e| walk::assigned(e, &mut |id| steady &= f.coef(id) == 0));
        }
        steady
    }

    /// 从第 `from` 条起新记的关系，是照着 `among` 这几个表达式记的。见 [`Cx::steady`]：对不上的作废。
    fn unsettle(&mut self, from: usize, among: &[Expr]) {
        if self.program.moving && from < self.known.len() {
            let mut moved = Vec::new();
            among.iter().for_each(|e| walk::assigned(e, &mut |id| moved.push(id)));
            for at in from..self.known.len() {
                self.dead[at] |= moved.iter().any(|id| self.known[at].coef(*id) != 0);
            }
        }
    }

    /// 找理由的时候拿给搜索看的关系：离得最近的那些还算数的，和正起着作用的不变式；另一半是它们各自的编号。
    fn visible(&self) -> (Vec<Lin>, Vec<u32>) {
        let mut seen: Vec<(u32, &Lin)> = Vec::new();
        for (at, h) in self.held.iter().enumerate().skip(self.held_base).rev() {
            if seen.len() < NEAR && !h.dead && self.place.get(&h.k) == Some(&at) {
                seen.push((HELD | h.k, &h.form));
            }
        }
        for at in (self.base..self.known.len()).rev() {
            if seen.len() >= NEAR {
                break;
            }
            if !self.dead[at] {
                seen.push(((at - self.base) as u32, &self.known[at]));
            }
        }
        seen.reverse();
        (seen.iter().map(|(_, form)| (*form).clone()).collect(), seen.iter().map(|(tag, _)| *tag).collect())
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

    /// 缓冲区 `id` 现在是空的：刚声明的，或者外面给的、刚进来的。长度不超过 0，也不小于 0。
    /// 往里加一个，这两条各挪一格，所以连着加了几个以后，“现在正好有几个”是知道的。
    fn empty(&mut self, id: LocalId) {
        self.know(Some(Lin::var(id)));
        self.know(Lin::var(id).times(-1));
    }

    /// `let x = 式子`：`x` 和这个式子相等，记成两条关系。
    /// 式子是对带契约的函数的调用的话，记下的是它 `ensures` 里结果和参数之间的那几条。
    /// 可变的变量只在程序写明关系里算上它们的时候才记。
    fn define(&mut self, id: LocalId, init: &Expr) {
        let program = self.program;
        // 缓冲区一开始是空的：长度 ≤ 0（不小于 0 是它的范围说的）。
        if program.buffer(id).is_some() {
            self.empty(id);
            return;
        }
        if !program.locals.get(id as usize).is_some_and(|l| l.ty == Ty::Int && (!l.mutable || program.moving)) {
            return;
        }
        let x = Lin::var(id);
        if let ExprKind::Invoke(k, args) = &init.kind {
            let promises = program.funcs.get(*k as usize).and_then(|f| f.contract.as_ref()).map_or(&[] as &[Rel], |c| c.promises.as_slice());
            for rel in promises {
                let fact = self.instance(rel, args, Some(&x)).filter(|f| self.steady(f, args));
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
        match combine(form, &|tag| self.fact(tag), *mu, terms) {
            Ok(left) => {
                if !self.quiet {
                    self.notes.cite(terms);
                }
                Ok(sup(&left, &|id| self.range_now(id)).map(|most| most.div_euclid(i128::from(*mu))))
            }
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
        let found = if self.program.moving {
            // 有的关系作废了，还有不变式：挑出来给搜索看，找到以后把“第几个”换回理由里用的编号。
            let (facts, tags) = self.visible();
            search(form, &facts, &|id| self.range_now(id), &self.notes.work).map(|mut found| {
                found.terms.iter_mut().for_each(|(at, _)| *at = tags[*at as usize]);
                found.terms.sort_by_key(|(tag, _)| *tag);
                found
            })
        } else {
            search(form, &self.known[self.base..], &|id| self.range_now(id), &self.notes.work)
        };
        if let Some(found) = found {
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
                // 借来的缓冲区：现在有 0 到最多几个成员，别的什么都不知道。
                Need::Within(..) | Need::Any | Need::Buffer => {}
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
        // 调用自己的函数（S25）。次数用完以后交出的那个值也是它可能交出来的：它要守 `ensures`，也并进交出来的值里。
        // 函数体里调用自己的那一处不再往里走：给的参数照契约核对（深度不小于下限就在这里），交出来的值只知道类型和 `ensures`
        // ——这是照“调用了多少层”归纳的：里面那一层要是守契约，这一层核对下来也守。
        let mut spare = None;
        if let Some(recur) = &func.recur {
            let (mut value, price) = self.expr(&recur.otherwise)?;
            // 这个值自己就不在保证的范围里：报在它上面，比最后说“函数交出来的可能是…”好找。
            if let (Some(promise), Abs::Int(got)) = (&contract.ensures, &value) {
                if got.lo < promise.lo || got.hi > promise.hi {
                    let want = Range { lo: promise.lo, hi: promise.hi };
                    self.fail(recur.otherwise.at, &format!("calls … else 后面的值是{}，ensures 保证的却是{}", describe(*got), describe(want)), "次数用完的时候函数交出的就是这个值，它也要守 ensures。换一个在保证的范围里的值；或者把 ensures 放宽", ())?;
                }
            }
            self.kept(&recur.otherwise, &mut value)?;
            let mut back = self.top(&func.ret);
            if let (Some(promise), Abs::Int(_)) = (&contract.ensures, &back) {
                back = Abs::Int(Range { lo: promise.lo, hi: promise.hi });
            }
            self.inside = Some((k, Summary { fixed: price.fixed, per: vec![0; func.params as usize], value: back }));
            spare = Some(value);
        }
        self.returned.push(None);
        let body = self.block(&func.body);
        let early = self.returned.pop().flatten();
        let (tail, mut cost) = body?;
        let mut abs = match early {
            Some(early) => join(tail, early).unwrap_or_else(|| self.top(&func.ret)),
            None => tail,
        };
        if let Some(spare) = spare {
            abs = join(abs, spare).unwrap_or_else(|| self.top(&func.ret));
        }
        let mut per: Vec<u128> = params.clone().map(|id| cost.take(id)).collect();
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
        // 调用自己的函数：上面得到的是函数体走一遍的账。从外面调用一次，函数体最多走 `calls` 遍，每一遍给的文字
        // 都不比参数上写的 max 长：一遍最坏多少（文字都按最长算）乘上遍数，就是这一次调用的账，和这一次给的文字多长无关。
        let mut fixed = cost.fixed;
        if let Some(recur) = &func.recur {
            for (c, need) in per.iter().zip(contract.needs.iter().chain(std::iter::repeat(&Need::Any))) {
                let max = if let Need::Max(max) = need { *max } else { self.longest };
                fixed = fixed.saturating_add(c.saturating_mul(u128::from(max)));
            }
            fixed = fixed.saturating_mul(u128::from(recur.calls));
            per.iter_mut().for_each(|c| *c = 0);
        }
        Ok(Summary { fixed, per, value: abs })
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
                    // 调用自己的时候深度减过了头：最常见的是忘了先看它还够不够减。
                    if func.recur.as_ref().is_some_and(|r| r.depth as usize == i) && self.inside.is_some() && got.lo < *lo {
                        let hint = format!("调用自己之前先看深度还够不够减，不够就不往下走了：if {param} <= {lo} {{ return …; }}（写 {param} == {lo} 不行：它只说明“不等于”，范围收不窄）");
                        self.fail(arg.at, &format!("调用自己的时候，深度 `{param}` 可能减到{}，requires 里写的是{}", describe(got), describe(want)), &hint, ())?;
                        continue;
                    }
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
            // 借给这一次调用的缓冲区不算“赋过值”：看这条关系的时候，函数还没有开始跑，它还没变长。
            let form = self.instance(rel, args, None).filter(|f| args.iter().all(|a| matches!(a.kind, ExprKind::Lend(_)) || self.steady(f, std::slice::from_ref(a))));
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
        // 外面给的、往里写的缓冲区：一开始总是空的。
        for id in self.program.out_ids() {
            self.set(id, Abs::Plain);
            if self.notes.active() {
                self.empty(id);
            }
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
            Ty::Def(d) => Abs::Form(d.variants().iter().map(|v| v.fields.iter().map(|t| self.top(t)).collect()).collect()),
            Ty::Never => Abs::Nothing,
            Ty::Bool | Ty::Unit | Ty::Finding | Ty::Outcome | Ty::Change | Ty::FsError | Ty::Listener | Ty::Proc | Ty::Param(_) => Abs::Plain,
            // 从缓冲区里取出来的字节：放进去的时候每一处都核对过在 0 到 255 里。
            Ty::Byte => Abs::Int(Range { lo: 0, hi: 255 }),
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
            (Abs::Form(forms), Ty::Def(d)) if forms.len() == d.variants().len() && forms.iter().zip(d.variants()).all(|(form, v)| form.len() == v.fields.len()) => {
                Abs::Form(forms.into_iter().zip(d.variants()).map(|(form, v)| form.into_iter().zip(&v.fields).map(|(x, t)| self.fit(x, t)).collect()).collect())
            }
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
        self.here[i] = true;
        self.scope.push(id);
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
                // 自己定义的类型的第 k 种情况：各个成员对各自的那一个。
                let parts = match (variant, abs) {
                    (Variant::Of(k), Some(Abs::Form(forms))) => forms.get(*k as usize).filter(|items| items.len() == subs.len()),
                    _ => None,
                };
                let inner = match (variant, abs) {
                    (_, Some(Abs::Nothing)) => Some(&Abs::Nothing),
                    (Variant::Some, Some(Abs::Opt(x))) | (Variant::Ok, Some(Abs::Res(x, _))) | (Variant::Err, Some(Abs::Res(_, x))) => Some(&**x),
                    _ => None,
                };
                for (i, sub) in subs.iter().enumerate() {
                    self.bind(sub, parts.and_then(|items| items.get(i)).or(inner));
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
                    // 对不上才走这一段，走了就离开：后面的代码看到的是没走它的样子。
                    let mut fork = self.fork();
                    cost.add(&self.block(other)?.1);
                    self.arm(&mut fork, other.ty == Ty::Never);
                    fork.live += 1;
                    self.join(fork);
                }
                self.bind(pat, Some(&abs));
                if let (true, Pat::Bind(id), None) = (self.notes.active(), pat, else_) {
                    self.define(*id, init);
                }
            }
            Stmt::For { pat, iter, body, .. } => cost.add(&self.for_(pat, iter, body)?),
            Stmt::Assign { local, value } => cost.add(&self.assign(*local, value)?),
            Stmt::Push { local, value } => cost.add(&self.push(*local, value)?),
            Stmt::Put { local, index, value } => cost.add(&self.place(*local, index, value)?),
            Stmt::Expr(e) => cost.add(&self.expr(e)?.1),
        }
        Ok(cost)
    }

    /// `xs.push(值);`：先算值，再看放不放得下——长度 − (最多几个 − 1) ≤ 0。长度的范围一直是 0 到最多几个，
    /// 光看范围从来看不出来：每一处都要有理由，挂在那个值上。放进去以后长度多了 1：对不变式来说就是一句 `长度 += 1`
    /// （[`Cx::keep`]、[`Cx::changed`]）；记下的关系不作废，跟着挪一下（[`Cx::grow`]）。放进去的是什么不记。
    fn push(&mut self, local: LocalId, value: &Expr) -> R<Cost> {
        let (v, cost) = self.expr(value)?;
        let program = self.program;
        let Some((item, max)) = program.buffer(local) else { return Ok(cost) };
        self.byte(item, local, value, &v)?;
        let room = Lin::var(local).shift(1 - i128::from(max));
        if !self.proved(value, What::Room, room.as_ref(), true)? {
            let name = program.locals.get(local as usize).map_or("?", |l| l.name.as_str());
            self.fail(value.at, &format!("往缓冲区 `{name}` 里加的时候，看不出它还没满：它最多放 {max} 个"), &format!("加之前先判断：if {name}.len() >= {max} {{ return …; }}——满了以后交出什么由你定；在循环里也可以 break"), ())?;
        }
        let one = Expr { ty: Ty::Int, kind: ExprKind::Int(1), at: value.at };
        let step = Some((&one, false));
        self.wish(local, value, step);
        let kept = self.keep(local, value, step)?;
        self.changed(local, value, Some((Range::one(1), false)), &kept);
        // 核对过的那几条不变式：长度一变把它们作废了，现在重新起作用。
        for (k, form) in kept {
            self.revive(k, form);
        }
        Ok(cost)
    }

    /// 往成员是 `Byte` 的缓冲区里放的数，得从范围就看得出来在 0 到 255 里。
    fn byte(&self, item: &Ty, local: LocalId, value: &Expr, v: &Abs) -> R<()> {
        let r = Self::range_of(v);
        if *item != Ty::Byte || matches!(v, Abs::Nothing) || (r.lo >= 0 && r.hi <= 255) {
            return Ok(());
        }
        let name = self.program.locals.get(local as usize).map_or("?", |l| l.name.as_str());
        let hint = "先限制住范围再放：let b = …; if b >= 0 && b <= 255 { … }。一位数字写成字节是 b'0' + d（d 在 0 到 9 里），文字的第几个字节 text[i] 本来就在这个范围里";
        self.fail(value.at, &format!("缓冲区 `{name}` 的成员是 Byte，放进去的数要在 0 到 255 里：这里可能是 {} 到 {}", r.lo, r.hi), hint, ())
    }

    /// `xs[下标] = 值;`：先算下标，再算值，然后看下标是不是比缓冲区现在的长度小——下标 − 长度 + 1 ≤ 0，
    /// 要有理由，挂在那个值上。长度没有变，记下的关系都照旧。
    fn place(&mut self, local: LocalId, index: &Expr, value: &Expr) -> R<Cost> {
        let (i, mut cost) = self.expr(index)?;
        let mut i = Self::range_of(&i);
        if i.lo < 0 {
            i = self.tighten(index, i)?;
        }
        if i.lo < 0 {
            self.fail(index.at, "下标可能是负数", "下标从 0 数起。先判断再改：if i >= 0 { … }；从文件里解析出来的数要先限制住范围", ())?;
        }
        let (v, c) = self.expr(value)?;
        cost.add(&c);
        let program = self.program;
        let Some((item, max)) = program.buffer(local) else { return Ok(cost) };
        self.byte(item, local, value, &v)?;
        // 下标的式子读的是变量现在的值：算那个值的时候要是给它里面的变量赋过值，就和刚才算出来的下标对不上了。
        let form = lin(program, index).filter(|f| self.steady(f, std::slice::from_ref(value))).and_then(|f| f.plus(&Lin::var(local), -1)).and_then(|f| f.shift(1));
        if !self.proved(value, What::Place, form.as_ref(), true)? {
            let name = program.locals.get(local as usize).map_or("?", |l| l.name.as_str());
            if i64::from(max) <= i.lo {
                self.fail(index.at, &format!("下标超出了缓冲区 `{name}` 的长度：它最多 {max} 个成员，下标最大到 {}", max - 1), "下标从 0 数起：有 n 个成员的时候，最后一个是 [n - 1]", ())?;
            }
            let hint = match index.kind {
                ExprKind::Int(n) => format!("先看里面够不够多再改：if {name}.len() > {n} {{ {name}[{n}] = …; }}。要往后加一个，用 {name}.push(值);"),
                _ => format!("先判断再改：if i < {name}.len() {{ {name}[i] = …; }}（i 是下标）。要往后加一个，用 {name}.push(值);"),
            };
            self.fail(index.at, &format!("要改的下标可能超出缓冲区 `{name}` 现在的长度：改的只能是已经放进去的成员"), &hint, ())?;
        }
        Ok(cost)
    }

    fn assign(&mut self, local: LocalId, value: &Expr) -> R<Cost> {
        let i = local as usize;
        let int = self.program.locals.get(i).is_some_and(|l| l.ty == Ty::Int);
        // `x = x + d`、`x = x - d`，还有反过来写的 `x = d + x`：累加。`d` 是哪个式子，是不是减。
        let step = match &value.kind {
            ExprKind::Binary(op @ (BinOp::Add | BinOp::Sub), a, b) if int => {
                let is_it = |e: &Expr| matches!(e.kind, ExprKind::Local(id) if id == local);
                if is_it(a) {
                    Some((&**b, *op == BinOp::Sub))
                } else if *op == BinOp::Add && is_it(b) {
                    Some((&**a, false))
                } else {
                    None
                }
            }
            _ => None,
        };
        if let (true, Some((d, minus))) = (self.quiet, step) {
            // 预跑时不把累加当成“赋了一个新值”，而是记下它最多能把 x 推多远。
            // 这一句最多执行 `times` 次，每次最多推 d 那么多。
            let (d, cost) = self.expr(d)?;
            let d = Self::range_of(&d);
            let (grow, shrink) = ((i128::from(d.hi)).max(0) as u128, (-i128::from(d.lo)).max(0) as u128);
            let (up, down) = if minus { (shrink, grow) } else { (grow, shrink) };
            let seen = &mut self.seen[i];
            seen.up = seen.up.saturating_add(up.saturating_mul(self.times));
            seen.down = seen.down.saturating_add(down.saturating_mul(self.times));
            self.wish(local, value, step);
            self.changed(local, value, Some((d, minus)), &[]);
            return Ok(cost);
        }
        // 正式的一遍照常把整个式子算一遍（账不变）；`d` 在什么范围里，算到它的时候顺手记下。
        let watch = std::mem::replace(&mut self.watch, step.map(|(d, _)| std::ptr::from_ref(d)));
        let done = self.expr(value);
        self.watch = watch;
        let (abs, cost) = done?;
        let by = step.and_then(|(_, minus)| Some((self.caught.take()?, minus)));
        if let (true, Abs::Int(r)) = (int, abs) {
            let base = &mut self.seen[i].base;
            *base = Some(base.map_or(r, |b| b.hull(r)));
        }
        self.wish(local, value, step);
        let kept = self.keep(local, value, step)?;
        self.changed(local, value, by, &kept);
        // 核对过的那几条：赋值把它们作废了，现在重新起作用。
        for (k, form) in kept {
            self.revive(k, form);
        }
        Ok(cost)
    }

    /// 找理由的时候：过了这一句赋值，哪些关系（换成新的值来说）成立，记下来——下一趟拿它们到外面各层循环上试着当不变式。
    /// 加了 `d` 的：原来说 `x` 的关系，现在说的是 `x − d`。直接赋了一个一次式子的：`x` 等于它。
    /// 预跑的时候也记：正式的那一遍碰到第一个过不去的地方就停了，走不到后面的赋值。
    fn wish(&self, id: LocalId, value: &Expr, step: Option<(&Expr, bool)>) {
        if !self.notes.seek || !self.program.moving {
            return;
        }
        let nodes: Vec<u32> = self.rings[self.rings_base..].iter().filter_map(|ring| ring.node).collect();
        if nodes.is_empty() {
            return;
        }
        let mut forms: Vec<Lin> = Vec::new();
        match step {
            Some((d, minus)) => {
                let Some(d) = lin(self.program, d).filter(|d| d.coef(id) == 0) else { return };
                for at in (self.base.max(self.known.len().saturating_sub(NEAR))..self.known.len()).rev() {
                    let c = self.known[at].coef(id);
                    if forms.len() < PROPOSALS && c != 0 && !self.dead[at] {
                        forms.extend(self.known[at].plus(&d, if minus { c } else { -c }));
                    }
                }
            }
            None => {
                let Some(now) = lin(self.program, value).filter(|now| now.coef(id) == 0) else { return };
                let x = Lin::var(id);
                forms.extend(x.plus(&now, -1));
                forms.extend(now.plus(&x, -1));
            }
        }
        for form in forms.iter().filter(|form| small(form)) {
            nodes.iter().for_each(|node| self.notes.want(*node, form));
        }
    }

    /// 这一句赋值的右边挂着的“第几条不变式过了这一句还成立”，各自核对：不变式里这个变量换成新的值（累加的是旧值加上
    /// 那个数，直接赋的就是右边），照理由从赋值以前还算数的关系里加出来，不超过 0 才算。只在正式的一遍做。
    /// 那条不变式自己这时候不必还算数（前面别的赋值也许已经把它作废了）：这一句在它的循环里就行，
    /// 核对的是“这一句以后成立”，用不着它以前成立。出了循环还起着作用的，也可以这样接着往下带。
    /// 找理由的时候，外面各层循环带着的、提到这个变量的不变式，先各找一次。
    /// 给出成立的那几条（第几条，式子）：赋值以后它们接着起作用，这一句也不算进它们“转一圈变了多少”。
    fn keep(&self, id: LocalId, value: &Expr, step: Option<(&Expr, bool)>) -> R<Vec<(u32, Lin)>> {
        let mut kept = Vec::new();
        let Some(node) = self.notes.id(value).filter(|_| !self.quiet && self.program.moving) else { return Ok(kept) };
        let put = |form: &Lin| -> Option<Lin> {
            let c = form.coef(id);
            match step {
                Some((d, minus)) => form.plus(&lin(self.program, d)?, if minus { -c } else { c }),
                None => form.plus(&Lin::var(id), -c)?.plus(&lin(self.program, value)?, c),
            }
        };
        let rings = || self.rings[self.rings_base..].iter().rev().flat_map(|ring| &ring.entered);
        if self.seeking() {
            // 每一层循环各试最多 `PROPOSALS` 条，不是一共：套得深的时候，要用的那一条常常在最外面那层。
            // 总共花多少力气，由 `work` 管着。
            let inside = self.rings[self.rings_base..].iter().rev().flat_map(|ring| ring.entered.iter().filter(|(_, form)| form.coef(id) != 0).take(PROPOSALS));
            let alive = self.held.iter().enumerate().skip(self.held_base).rev().filter(|(at, h)| !h.dead && self.place.get(&h.k) == Some(at) && h.form.coef(id) != 0).take(PROPOSALS);
            let mut tried: Vec<u32> = Vec::new();
            for (k, form) in inside.map(|(k, form)| (*k, form)).chain(alive.map(|(_, h)| (h.k, &h.form))) {
                if tried.contains(&k) {
                    continue;
                }
                tried.push(k);
                if let Some(after) = put(form) {
                    self.find(value, What::Kept(k), &after, Some(1));
                }
            }
        }
        for k in self.notes.kept_on(node) {
            let Some(proof) = self.notes.get(node, What::Kept(k), true) else { continue };
            let no = |why: &str| Diag::new(span(value.at), format!("程序带着的一条不变式用不上：{why}")).hint(PROOF_HINT);
            // 这一句得在那条不变式的循环里（或者它出了循环还起着作用），而且它提到了这个变量。
            let form = rings().find(|(n, _)| *n == k).map(|(_, f)| f).or_else(|| self.fact(HELD | k));
            let Some(form) = form.filter(|f| f.coef(id) != 0) else { return Err(no("说它过了一句赋值还成立，可这一句不在它的循环里，或者它说的不是这个变量")) };
            let Some(after) = put(form) else { return Err(no("说它过了一句赋值还成立，可赋的值不是一次式子")) };
            let left = combine(&after, &|tag| self.fact(tag), proof.0, &proof.1).map_err(no)?;
            // 用到了哪几条不变式。它自己不算：一条不变式不能只靠“自己守得住自己”就算用上了。
            let others: Vec<(u32, u64)> = proof.1.iter().copied().filter(|(tag, _)| *tag != HELD | k).collect();
            self.notes.cite(&others);
            if sup(&left, &|id| self.range_now(id)).is_none_or(|most| most.div_euclid(i128::from(proof.0)) > 0) {
                return Err(no("过了一句赋值不一定还成立"));
            }
            kept.push((k, form.clone()));
        }
        Ok(kept)
    }

    /// 变量 `id` 被赋了值。`by` 是累加的那个数的范围、是不是减；不是累加就是 `None`。
    /// 只有程序写明关系里算上可变变量的时候才有事可做：外面各层循环记下它这一圈变了多少；提到它的关系作废；
    /// 直接赋的值要是个一次式子（里面没有它自己），它从这里起就等于那个式子。
    /// `kept` 是过了这一句还成立的那几条不变式（见 [`Cx::keep`]）：这一句另外记在它们名下。
    fn changed(&mut self, id: LocalId, value: &Expr, by: Option<(Range, bool)>, kept: &[(u32, Lin)]) {
        if !self.program.moving {
            return;
        }
        let by = by.map(|(d, minus)| if minus { (-i128::from(d.hi), -i128::from(d.lo)) } else { (i128::from(d.lo), i128::from(d.hi)) });
        // 从里往外：这一句在里面那层循环的一圈里最多执行 1 次，在外面一层的一圈里最多执行“里面那层的圈数”次。
        let mut times: u128 = 1;
        for ring in self.rings[self.rings_base..].iter_mut().rev() {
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
        if by.is_none() && self.notes.active() && self.program.locals.get(id as usize).is_some_and(|l| l.ty == Ty::Int) {
            if let Some(now) = lin(self.program, value).filter(|f| f.coef(id) == 0) {
                let x = Lin::var(id);
                self.know(x.plus(&now, -1));
                self.know(now.plus(&x, -1));
            }
        }
    }

    /// 一条不变式进循环的时候成不成立：循环变量换成开头，照它带的理由把已知的关系加起来。不成立的话说为什么。
    fn starts(&self, inv: &Inv, var: Option<LocalId>, first: Option<&Lin>) -> Result<(), &'static str> {
        // 说的只能是进循环时看得见的变量（它们在循环里要么不变，要么是计数器），和这个循环自己的循环变量。
        if inv.form.terms.iter().any(|(id, _)| Some(*id) != var && !self.here.get(*id as usize).copied().unwrap_or(false)) {
            return Err("里面有一个进循环时还看不见的变量");
        }
        let coef = var.map_or(0, |i| inv.form.coef(i));
        let start = match (coef, var) {
            (0, _) => Some(inv.form.clone()),
            (_, Some(i)) => first.and_then(|first| inv.form.plus(&Lin::var(i), -coef)?.plus(first, coef)),
            _ => None,
        };
        let Some(start) = start else { return Err("里面有循环变量，可循环的开头不是一次式子") };
        let left = combine(&start, &|tag| self.fact(tag), inv.mu, &inv.by)?;
        match sup(&left, &|id| self.range_now(id)) {
            Some(most) if most.div_euclid(i128::from(inv.mu)) <= 0 => Ok(()),
            _ => Err("进循环的时候不一定成立"),
        }
    }

    /// 进循环：挂在这个循环上的不变式，各自核对“进循环时成立”。要在“循环体里会被赋值的变量”的关系作废之前做。
    /// 给出（第几条，式子）。只在正式的一遍做；找理由的时候，还会试着提几条新的。
    fn enter(&mut self, at: &Expr, var: Option<LocalId>, first: Option<&Lin>, touched: &[LocalId]) -> R<Vec<(u32, Lin)>> {
        let mut entered: Vec<(u32, Lin)> = Vec::new();
        let Some(node) = self.notes.id(at).filter(|_| !self.quiet && self.program.moving) else { return Ok(entered) };
        let mut ids: Vec<u32> = self.notes.held_on(node).collect();
        if self.seeking() {
            ids.extend(self.propose(node, var, first, touched));
            // 前几趟走循环体时想到的：进循环时成不成立，现找理由。
            let wanted = self.notes.wanted_on(node);
            if !wanted.is_empty() {
                let (facts, tags) = self.visible();
                for form in wanted {
                    let coef = var.map_or(0, |i| form.coef(i));
                    let start = match (coef, var) {
                        (0, _) => Some(form.clone()),
                        (_, Some(i)) => first.and_then(|first| form.plus(&Lin::var(i), -coef)?.plus(first, coef)),
                        _ => None,
                    };
                    let found = start.and_then(|start| search(&start, &facts, &|id| self.range_now(id), &self.notes.work)).filter(|found| found.bound <= 0);
                    if let Some(mut found) = found {
                        found.terms.iter_mut().for_each(|(at, _)| *at = tags[*at as usize]);
                        found.terms.sort_by_key(|(tag, _)| *tag);
                        ids.extend(self.notes.propose(node, &form, found.mu, found.terms));
                    }
                }
            }
        }
        for k in ids {
            let Some(inv) = self.notes.invariant(k) else { continue };
            let tentative = self.notes.tentative(k);
            match self.starts(&inv, var, first) {
                // 试着提的那些用了什么不算数：留不留下还不一定。
                Ok(()) if !tentative => self.notes.cite(&inv.by),
                Ok(()) => {}
                Err(_) if tentative => continue,
                Err(why) => return Err(Diag::new(span(at.at), format!("程序带着的一条不变式用不上：{why}")).hint(PROOF_HINT)),
            }
            if !entered.iter().any(|(j, _)| *j == k) {
                entered.push((k, inv.form));
            }
        }
        Ok(entered)
    }

    /// 试着提不变式（这是找，不是核对）：进循环时还算数的关系里，提到了循环体里会变的变量的，各试一条。
    /// 预跑时量过这个循环转一圈各个变量最多变多少：关系 `R ≤ 0` 一圈最多变大 `D` 的话，
    /// `R − D × (循环变量 − 开头) ≤ 0` 进循环时就是 `R`，转一圈也守得住。`D` 是 0 的，就是 `R` 自己。
    fn propose(&self, node: u32, var: Option<LocalId>, first: Option<&Lin>, touched: &[LocalId]) -> Vec<u32> {
        let Some(drift) = self.notes.drift(node) else { return Vec::new() };
        let mut moving = touched.to_vec();
        moving.sort_unstable();
        let moves = |f: &Lin| f.terms.iter().any(|(id, _)| moving.binary_search(id).is_ok());
        let first = first.filter(|f| !moves(f));
        let mut sources: Vec<(u32, &Lin)> = Vec::new();
        for (at, h) in self.held.iter().enumerate().skip(self.held_base).rev() {
            if sources.len() < PROPOSALS && !h.dead && self.place.get(&h.k) == Some(&at) && moves(&h.form) {
                sources.push((HELD | h.k, &h.form));
            }
        }
        for at in (self.base.max(self.known.len().saturating_sub(NEAR))..self.known.len()).rev() {
            if sources.len() >= PROPOSALS {
                break;
            }
            if !self.dead[at] && moves(&self.known[at]) {
                sources.push(((at - self.base) as u32, &self.known[at]));
            }
        }
        let mut out = Vec::new();
        for (tag, rel) in sources {
            let mut grows = Some(0i128);
            for (id, c) in &rel.terms {
                match drift.get(id) {
                    // 直接赋值的那几句先不算：到时候各自找“过了这一句还成立”的理由，找不到这一条自然守不住。
                    Some(d) => grows = grows.zip(d.worst(Drift { wild: d.wild, ..Drift::default() }, *c)).and_then(|(sum, more)| sum.checked_add(more)),
                    None if moving.binary_search(id).is_ok() => grows = None,
                    None => {}
                }
            }
            let form = match (grows, var, first) {
                (Some(0), _, _) => Some(rel.clone()),
                (Some(by), Some(i), Some(first)) => rel.plus(&Lin::var(i), -by).and_then(|f| f.plus(first, by)),
                _ => None,
            };
            if let Some(form) = form.filter(small) {
                out.extend(self.notes.propose(node, &form, 1, vec![(tag, 1)]));
            }
        }
        out
    }

    /// 出了循环：带进去的不变式，各自核对“转一圈以后还成立”——循环变量加了 1，每个变量这一圈最多变多少取最不利的，
    /// 式子没有变大。有理由说明“过了那一句这条不变式还成立”的赋值不算在里面：那一句以后式子不超过 0，
    /// 从那里往后还是只会再变大“别的赋值加起来”那么多。
    /// 成立的留下出了循环以后的样子：没有循环变量的原样；有的，循环变量换成结尾（`end` 给了才行）。
    fn after(&mut self, entered: Vec<(u32, Lin)>, turned: Option<Ring>, var: Option<LocalId>, end: Option<&Lin>, at: &Expr) -> R<()> {
        let Some(turned) = turned else { return Ok(()) };
        if self.quiet {
            // 预跑：把这一圈各个变量最多变多少记下来，正式那一遍提不变式的时候用。
            if let Some(node) = self.notes.id(at).filter(|_| self.notes.seek) {
                self.notes.drifted(node, self.stamp, &turned.moved);
            }
            return Ok(());
        }
        for (k, form) in entered {
            let coef = var.map_or(0, |i| form.coef(i));
            let mut grows = Some(coef);
            for (id, c) in form.terms.iter().filter(|(id, _)| Some(*id) != var) {
                if let Some(drift) = turned.moved.get(id) {
                    let spared = turned.spared.get(&(k, *id)).copied().unwrap_or_default();
                    grows = grows.zip(drift.worst(spared, *c)).and_then(|(sum, more)| sum.checked_add(more));
                }
            }
            if grows.is_none_or(|grows| grows > 0) {
                if self.notes.tentative(k) {
                    self.notes.spoil(k);
                    continue;
                }
                return Err(Diag::new(span(at.at), "程序带着的一条不变式用不上：转一圈以后不一定还成立").hint(PROOF_HINT));
            }
            let out = match (coef, var) {
                (0, _) => Some(form),
                (_, Some(i)) => end.and_then(|end| form.plus(&Lin::var(i), -coef)?.plus(end, coef)),
                _ => None,
            };
            if let Some(out) = out {
                self.hold(k, out);
            }
        }
        Ok(())
    }

    fn for_(&mut self, pat: &Pat, iter: &Iter, body: &Block) -> R<Cost> {
        let mut cost = Cost::default();
        let (mark, undo) = (self.roots.len(), self.mark());
        // 循环体里会被赋值的变量：进了循环，提到它们的关系就不算数了（上一圈可能改过）。
        let mut touched: Vec<LocalId> = Vec::new();
        if self.program.moving {
            walk::assigned_in(body, &mut |id| touched.push(id));
        }
        let still = |f: &Lin| !touched.iter().any(|id| f.coef(*id) != 0);
        // 带进循环的不变式；循环变量（`for i in a..b` 的 i）；出了循环能用来换掉循环变量的那个结尾。
        let entered;
        let (mut var, mut last) = (None, None);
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
                // 开头的式子读的是变量现在的值：算结尾的时候要是给它里面的变量赋过值，就和循环真正的开头对不上了。
                let from = from.filter(|f| self.steady(f, std::slice::from_ref(hi)));
                if let Pat::Bind(id) = pat {
                    var = self.program.locals.get(*id as usize).filter(|l| !l.mutable && l.ty == Ty::Int).map(|_| *id);
                }
                entered = self.enter(hi, var, from.as_ref(), &touched)?;
                touched.iter().for_each(|id| self.forget(*id));
                self.bind(pat, Some(&Abs::Int(Range { lo: l.lo, hi: h.hi.saturating_sub(1).max(l.lo) })));
                // 循环变量在两头之间：lo <= i、i < hi。开头、结尾里要是有循环体里会变的变量，这两条就说不成。
                if let Some(id) = var {
                    let i = Lin::var(id);
                    self.know(from.filter(still).and_then(|from| from.plus(&i, -1)));
                    self.know(to.clone().filter(still).and_then(|to| i.plus(&to, -1)).and_then(|f| f.shift(1)));
                }
                // 出了循环，循环变量可以换成结尾：要看得出开头不比结尾大（不然一圈都没转，说的还是开头）。
                last = to.filter(|to| l.hi <= h.lo && still(to));
                (rounds, None, None)
            }
            Iter::Each(seq) => {
                let (abs, c) = self.expr(seq)?;
                cost.add(&c);
                entered = self.enter(seq, None, None, &touched)?;
                touched.iter().for_each(|id| self.forget(*id));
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
        if self.program.moving {
            let node = match iter {
                Iter::Range(_, hi) => self.notes.id(hi),
                Iter::Each(seq) => self.notes.id(seq),
            };
            self.rings.push(Ring { rounds, moved: BTreeMap::new(), spared: BTreeMap::new(), node, entered: entered.clone() });
        }
        let (from, limit) = (self.flips.len(), self.held.len());
        for (k, form) in &entered {
            self.hold(*k, form.clone());
        }
        let body = self.block(body);
        self.times = outer;
        let turned = if self.program.moving { self.rings.pop() } else { None };
        self.restore(undo);
        // 外面的不变式在循环体里重新起过作用的：循环也许一圈没转，出来不算数。
        self.shut(from, limit);
        // 函数在循环里 `return` 出去的那一段：它是从整段文字里切出来的，出了循环就记在整段文字名下。
        if let (Some((id, whole)), Some(Some(seen))) = (own, self.returned.last_mut()) {
            reroot(seen, id, whole.root);
        }
        // 转一圈的账：这一圈本身、对一次模式、循环体。
        let mut round = body?.1;
        let at = match iter {
            Iter::Range(_, hi) => hi,
            Iter::Each(seq) => seq,
        };
        self.after(entered, turned, var, last.as_ref(), at)?;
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
        if self.watch == Some(std::ptr::from_ref(e)) {
            self.caught = match &abs {
                Abs::Int(r) => Some(*r),
                // 这里不会有值，说它是什么都行。
                Abs::Nothing => Some(Range::one(0)),
                _ => None,
            };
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
            // 借出去的缓冲区：不是值。它变长了多少，在调用那里记（[`Cx::lent`]）。
            ExprKind::Lend(_) => (Abs::Plain, Cost::default()),
            ExprKind::Call(func, args) => self.call(*func, args, e)?,
            ExprKind::Invoke(k, args) => self.invoke(*k, args, e)?,
            ExprKind::Make(variant, args) => {
                let (mut vals, cost) = self.all(args)?;
                // 自己定义的类型：这一种情况的成员就是给的这几个，别的情况里没有值。
                let made = match (variant, &e.ty) {
                    (Variant::Of(k), Ty::Def(d)) => {
                        let mut forms: Vec<Vec<Abs>> = d.variants().iter().map(|v| vec![Abs::Nothing; v.fields.len()]).collect();
                        match forms.get_mut(*k as usize) {
                            Some(form) if form.len() == vals.len() => *form = std::mem::take(&mut vals),
                            // 对不上（类型检查过的程序里不会出现）：退回“什么都不知道”。
                            _ => forms = d.variants().iter().map(|v| v.fields.iter().map(|t| self.top(t)).collect()).collect(),
                        }
                        Some(Abs::Form(forms))
                    }
                    _ => None,
                };
                let one = vals.pop().unwrap_or(Abs::Nothing);
                let abs = match (variant, made) {
                    (_, Some(made)) => made,
                    (Variant::Some, _) => Abs::Opt(Box::new(one)),
                    (Variant::None, _) => Abs::Opt(Box::new(Abs::Nothing)),
                    (Variant::Ok, _) => Abs::Res(Box::new(one), Box::new(Abs::Nothing)),
                    (Variant::Err, _) => Abs::Res(Box::new(Abs::Nothing), Box::new(one)),
                    (Variant::FsNotFound | Variant::FsDenied | Variant::FsTooBig | Variant::FsNotFile | Variant::FsOther, _) => Abs::Plain,
                    (Variant::Of(_), None) => self.top(&e.ty),
                };
                (abs, cost)
            }
            ExprKind::Field(inner, field) => {
                let (from, cost) = self.expr(inner)?;
                let abs = match (field, from) {
                    (Field::ListenerPort, _) => Abs::Int(Range { lo: 0, hi: MAX_PORT }),
                    (Field::ProcPid, _) => Abs::Int(Range { lo: 0, hi: MAX_PID }),
                    (Field::ListenerProcess | Field::ProcName, _) => Abs::Str(Text { root: None, max: MAX_NAME }),
                    // 自己定义的 struct 的第几个成员：造它的时候放进去的是什么样，取出来就是什么样。
                    (Field::Part(_), Abs::Nothing) => Abs::Nothing,
                    (Field::Part(i), Abs::Form(mut forms)) if forms.len() == 1 && (*i as usize) < forms[0].len() => forms.swap_remove(0).swap_remove(*i as usize),
                    (Field::Part(_), _) => self.top(&e.ty),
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
                // 右边走了或者没走：和没有 else 的 if 一样对。
                let mut fork = self.fork();
                self.assume(a, *op == BinOp::And);
                let (_, c) = self.expr(b)?;
                self.restore(undo);
                self.arm(&mut fork, b.ty == Ty::Never);
                fork.live += 1;
                self.join(fork);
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
                        self.within(e, *id, index, Self::range_of(&i), len, false)?;
                        *item
                    }
                    // 文字的第几个字节。文字可以是空的：光看范围从来不够，要有理由。
                    Abs::Str(text) => {
                        self.within(e, *id, index, Self::range_of(&i), Range { lo: 0, hi: length(text.max) }, true)?;
                        Abs::Int(Range { lo: 0, hi: 255 })
                    }
                    // 这个数组不会有值：这里走不到。
                    Abs::Nothing => Abs::Nothing,
                    _ => {
                        self.within(e, *id, index, Self::range_of(&i), Range { lo: 0, hi: i64::from(MAX_ARRAY) }, false)?;
                        self.top(&e.ty)
                    }
                };
                (item, cost)
            }
            ExprKind::Block(b) => self.block(b)?,
            ExprKind::If(cond, then, other) => {
                let (_, mut cost) = self.expr(cond)?;
                let undo = self.mark();
                let mut fork = self.fork();
                self.assume(cond, true);
                let (a, then_cost) = self.block(then)?;
                self.restore(undo);
                self.arm(&mut fork, then.ty == Ty::Never);
                let (b, other_cost) = match other {
                    Some(other) => {
                        self.assume(cond, false);
                        let out = self.expr(other)?;
                        self.restore(undo);
                        self.arm(&mut fork, other.ty == Ty::Never);
                        out
                    }
                    None => {
                        // 没有 else：条件不成立就什么都没走。
                        fork.live += 1;
                        (Abs::Plain, Cost::default())
                    }
                };
                self.join(fork);
                // 两个分支只走一个：账取贵的那个。
                cost.add(&then_cost.max(other_cost));
                (join(a, b).unwrap_or_else(|| self.top(&e.ty)), cost)
            }
            ExprKind::Match(subject, arms) => {
                let (subject, mut cost) = self.expr(subject)?;
                let (mut out, mut worst) = (Some(Abs::Nothing), Cost::default());
                // 各支的条件里要是有赋值，后面的支看到的就不是分岔时的样子了：那样不对各支，动过的不变式一律作废。
                let mut plain = true;
                arms.iter().filter_map(|arm| arm.guard.as_ref()).for_each(|g| walk::assigned(g, &mut |_| plain = false));
                let mut fork = self.fork();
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
                    match plain {
                        true => self.arm(&mut fork, arm.body.ty == Ty::Never),
                        false => {
                            self.shut(fork.from, fork.limit);
                            self.scrap(fork.shifts);
                        }
                    }
                    self.leave(roots, &mut [&mut guard, &mut body], &mut abs);
                    cost.add(&guard);
                    worst = worst.max(body);
                    out = out.and_then(|o| join(o, abs));
                }
                if plain {
                    self.join(fork);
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
        // 正在单独核对的函数调用它自己。
        if let (Some(contract), Some((_, summary))) = (&func.contract, self.inside.clone().filter(|(me, _)| *me == k as usize)) {
            let (abs, inside) = self.by_contract(func, start, contract, &summary, &vals, (e, args))?;
            args.iter().for_each(|a| self.lent(a));
            cost.add(&inside);
            return Ok((abs, cost));
        }
        let summaries = self.summaries;
        if let (Some(contract), Some(Some(summary))) = (&func.contract, summaries.get(k as usize)) {
            let (abs, inside) = self.by_contract(func, start, contract, summary, &vals, (e, args))?;
            args.iter().for_each(|a| self.lent(a));
            cost.add(&inside);
            return Ok((abs, cost));
        }
        // 函数自己的变量，连同参数，出了这次调用就看不见了。
        let (mark, undo) = (self.roots.len(), self.mark());
        // 参数拿到值。传进来的文字要是从调用方的某个变量里切出来的，账还是记在那个变量头上；不是的话，参数自己当根。
        for (i, abs) in vals.into_iter().take(func.params as usize).enumerate() {
            self.set(start.saturating_add(i as LocalId), abs);
        }
        // 函数体里看不到调用方知道的关系：它里面的理由是各处调用共用的。调用方的不变式、调用方的循环，在函数体里也都不算。
        let bases = (std::mem::replace(&mut self.base, self.known.len()), std::mem::replace(&mut self.held_base, self.held.len()), std::mem::replace(&mut self.rings_base, self.rings.len()));
        self.returned.push(None);
        let body = self.block(&func.body);
        self.restore(undo);
        (self.base, self.held_base, self.rings_base) = bases;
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
    /// `text` 是说 `array` 里放的是文字：取的是字节，`len` 是它有多少字节。
    fn within(&self, e: &Expr, array: LocalId, index: &Expr, mut i: Range, len: Range, text: bool) -> R<()> {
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
            if text {
                let hint = match index.kind {
                    ExprKind::Int(n) => format!("先看文字够不够长再取：if {name}.len() > {n} {{ … {name}[{n}] … }}；在循环里可以写 if {name}.len() <= {n} {{ continue; }}"),
                    _ => format!("先判断再取：if i < {name}.len() {{ … {name}[i] … }}（i 是下标）；或者用 for i in 0..{name}.len() 来走"),
                };
                if len.hi <= i.lo {
                    return self.fail(index.at, &format!("下标超出了文字 `{name}` 的长度：它最多 {} 个字节，下标最大到 {}", len.hi, len.hi - 1), "下标从 0 数起，数的是字节：有 n 个字节的文字，最后一个是 [n - 1]", ());
                }
                return self.fail(index.at, &format!("下标可能超出文字 `{name}` 的长度：它最多 {} 个字节，可能比这短", len.hi), &hint, ());
            }
            let hint = match index.kind {
                ExprKind::Int(n) => format!("先看数组够不够长再取：if {name}.len() > {n} {{ … {name}[{n}] … }}；在循环里可以写 if {name}.len() <= {n} {{ continue; }}"),
                _ => format!("先判断再取：if i < {name}.len() {{ … {name}[i] … }}（i 是下标）；或者用 for i in 0..{name}.len() 来走"),
            };
            // 缓冲区：现在放了几个，只有关系说得清。
            if self.program.buffer(array).is_some() {
                if len.hi <= i.lo {
                    return self.fail(index.at, &format!("下标超出了缓冲区 `{name}` 的长度：它最多 {} 个成员，下标最大到 {}", len.hi, len.hi - 1), "下标从 0 数起：有 n 个成员的时候，最后一个是 [n - 1]", ());
                }
                let hint = match index.kind {
                    ExprKind::Int(n) => format!("先看里面够不够多再取：if {name}.len() > {n} {{ … {name}[{n}] … }}"),
                    _ => format!("先判断再取：if i < {name}.len() {{ … {name}[i] … }}（i 是下标）；或者用 for i in 0..{name}.len() 来走（循环体里不往 {name} 里加东西的话）"),
                };
                return self.fail(index.at, &format!("下标可能超出缓冲区 `{name}` 现在的长度：取的只能是已经放进去的成员"), &hint, ());
            }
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
            // 有多少字节：不看内容，只知道不超过这段文字最长多少。
            Func::StrLen => match vals.first() {
                Some(Abs::Str(t)) => Abs::Int(Range { lo: 0, hi: length(t.max) }),
                Some(Abs::Nothing) => Abs::Nothing,
                _ => Abs::Int(Range { lo: 0, hi: length(self.longest) }),
            },
            // 取出来的是原来那段文字里的一截：不比它长，也不比要的字节数长。要的字节数说得出比原文短的，就照它算
            // （这一截可以和别的一截重叠，不能记在原文名下摊着算）；说不出的，和 `trim` 一样当成原文的一部分。
            Func::StrSubstr => {
                let most = match vals.get(2) {
                    Some(Abs::Int(r)) => r.hi.max(0) as u64,
                    _ => u64::MAX,
                };
                Abs::Opt(Box::new(Abs::Str(if most < recv.max { Text { root: None, max: most } } else { recv })))
            }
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

    /// 接下来的代码里 `cond` 是真（或假）：把能由它收窄的整数变量收窄。只管不可变的变量（或者数组变量、文字变量的 `.len()`）和写明的数字比大小。
    fn assume(&mut self, cond: &Expr, truth: bool) {
        let mut facts = Vec::new();
        self.facts(cond, truth, &mut facts);
        for (id, range) in facts {
            // 和已经知道的范围没有重叠：这段代码走不到，不用管。
            let narrowed = match self.vals.get(id as usize) {
                Some(Some(Abs::Int(now))) => now.meet(range).map(Abs::Int),
                // 说的是数组的长度。
                Some(Some(Abs::Arr(item, now))) => now.meet(range).map(|len| Abs::Arr(item.clone(), len)),
                // 说的是文字有多少字节：只收“最长多少”那一头（文字本来就可以是空的，“至少多少”靠关系）。
                Some(Some(Abs::Str(t))) => Range { lo: 0, hi: length(t.max) }.meet(range).map(|len| Abs::Str(Text { root: t.root, max: len.hi as u64 })),
                _ => None,
            };
            let Some(narrowed) = narrowed else { continue };
            let old = self.vals[id as usize].replace(narrowed);
            self.undo.push((id, old));
        }
        if self.notes.active() {
            let from = self.known.len();
            self.learn(cond, truth);
            self.unsettle(from, std::slice::from_ref(cond));
        }
    }

    /// 现在收窄了几个变量、知道了几条关系、有几条不变式起着作用、看得见几个变量、关系挪过几笔：出了这一段，退回到这里。
    fn mark(&self) -> (usize, usize, usize, usize, usize) {
        (self.undo.len(), self.known.len(), self.held.len(), self.scope.len(), self.shifts.len())
    }

    fn restore(&mut self, (undo, known, held, scope, shifts): (usize, usize, usize, usize, usize)) {
        while self.undo.len() > undo {
            if let Some((id, old)) = self.undo.pop() {
                self.vals[id as usize] = old;
            }
        }
        self.known.truncate(known);
        self.dead.truncate(known);
        self.held.truncate(held);
        for id in self.scope.drain(scope..) {
            self.here[id as usize] = false;
        }
        // 这一段里挪过的关系：还在的接着记着（它们照挪过的样子算数——这一段是真的走过了），出了作用域的不用记了。
        let from = shifts.min(self.shifts.len());
        let still: Vec<(usize, i128)> = self.shifts.drain(from..).filter(|(at, _)| *at < known).collect();
        self.shifts.extend(still);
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

/// 比大小的一边说的是哪个变量：变量自己，或者数组变量、文字变量的 `.len()`（那就是在说它的长度）。
fn subject(e: &Expr) -> Option<LocalId> {
    match &e.kind {
        ExprKind::Local(id) => Some(*id),
        ExprKind::Call(Func::ArrayLen | Func::StrLen, args) => match args.as_slice() {
            [Expr { kind: ExprKind::Local(id), .. }] => Some(*id),
            _ => None,
        },
        _ => None,
    }
}

/// 一段文字最长这么多字节，写成 `Int` 的范围的一头。
fn length(max: u64) -> i64 {
    i64::try_from(max).unwrap_or(i64::MAX)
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
        Abs::Form(forms) => forms.iter_mut().flatten().for_each(|i| texts(i, f)),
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
