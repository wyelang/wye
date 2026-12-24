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
//! 会停，靠的是三件事：语法里没有 `while`，函数不能调用自己（S1、S9）；每个 `for` 遍历的东西都有上界（这里核对）；
//! 标准库里没有不会停的函数。不崩溃，靠的是：没有下标和 `unwrap`（S1、S2）；
//! 除数不会是 0、算术不会溢出（这里核对）。

use wye_core::cost::{GRAIN, MAX_FILES, MAX_FILE_NAME, MAX_LISTENERS, MAX_MODE, MAX_NAME, MAX_PID, MAX_PORT, MAX_PROCS, SYSTEM};
use wye_core::ir::{At, BinOp, Block, Expr, ExprKind, FnContract, Function, Iter, LocalId, Need, Pat, Program, Stmt, UnOp};
use wye_core::stdlib::{Field, Func, Variant};
use wye_core::ty::Ty;
use wye_core::walk;
use wye_perms::card::size;
use wye_syntax::{Diag, Span};

use crate::form::Cost;
use crate::value::{join, reroot, strip, strip_if, Abs, Count, Range, Text};

type R<T> = Result<T, Diag>;

/// 一个节点：一步。
const NODE: u128 = GRAIN as u128;
/// 扫文字按 64 字节一步收，不足的算一步：往上取整最多多收这么多粒。
const ROUND: u128 = GRAIN as u128 - 1;

/// 预跑的遍数。
const PASSES: usize = 3;

/// 算出来的最坏情况。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Measured {
    /// 最坏要这么多步。
    pub steps: u64,
    /// 各次 `fs::read`、`fs::read_dir` 的 `max:` 加起来（在循环里的按圈数算）。
    pub bytes: u64,
}

/// 只算，不和契约比。在自己开的栈上跑。
pub fn measure(program: &Program) -> R<Measured> {
    wye_syntax::stack::on_own_stack(|| measure_on_this_stack(program))
}

pub fn measure_on_this_stack(program: &Program) -> R<Measured> {
    let longest = longest(program);
    let summaries = summaries(program)?;
    // 可变的整数变量先当作“什么值都可能”预跑几遍，只为了收集它们实际被赋过哪些值（预跑不报错）。
    // 每一遍的结果都是可靠的（只会说宽，不会说窄）；后一遍在前一遍的基础上算，
    // 能把“由别的计数器累加出来的计数器”也收窄。遍数是固定的，不是跑到不变为止。
    let mut ranges = vec![Range::FULL; program.locals.len()];
    for _ in 0..PASSES {
        let mut cx = Cx::new(program, longest, ranges, true, &summaries);
        cx.params();
        let _ = cx.block(&program.body);
        ranges = cx.ranges();
    }
    let mut cx = Cx::new(program, longest, ranges, false, &summaries);
    cx.params();
    let (_, mut cost) = cx.block(&program.body)?;
    // 走到这里账里不该再有变量；万一有，按最长的文字算。
    let left: Vec<LocalId> = cost.per.keys().copied().collect();
    cost.settle(&left, &cx.root_max);
    let steps = cost.fixed.div_ceil(u128::from(GRAIN));
    match (u64::try_from(steps), u64::try_from(cx.bytes)) {
        (Ok(steps), Ok(bytes)) if cost.fixed < u128::MAX && cx.bytes < u128::MAX => Ok(Measured { steps, bytes }),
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
    let done = summaries(program)?;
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

/// 程序里任何一段文字都不会比这更长：文字只能来自读进来的文件、写在程序里的字面量、文件名、端口表和进程表里的名字，
/// 而且只能切短，不能拼长。
fn longest(program: &Program) -> u64 {
    let mut longest = program.params.iter().copied().fold(MAX_NAME, u64::max);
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
fn summaries(program: &Program) -> R<Vec<Option<Summary>>> {
    // 每个函数里（连同它一路调用下去的）写着的最长的一段文字。
    let mut written: Vec<u64> = Vec::with_capacity(program.funcs.len());
    for func in &program.funcs {
        let mut most = 0;
        walk::exprs_in(&func.body, &mut |e| match &e.kind {
            ExprKind::Str(s) => most = most.max(s.len() as u64),
            ExprKind::Invoke(k, _) => most = most.max(written.get(*k as usize).copied().unwrap_or(0)),
            _ => {}
        });
        written.push(most);
    }
    let mut done: Vec<Option<Summary>> = Vec::with_capacity(program.funcs.len());
    for (k, func) in program.funcs.iter().enumerate() {
        let summary = match &func.contract {
            Some(contract) => {
                // 这个函数里任何一段文字都不会比这更长：文字只能来自参数和写在函数里的字面量，而且只能切短
                // （函数碰不了系统，读不进别的文字——权限那一层在这之前核对过）。
                let longest = contract.needs.iter().fold(written[k], |most, need| if let Need::Max(max) = need { most.max(*max) } else { most });
                // 和整个程序一样：先预跑几遍收集可变整数的范围，再正式走一遍。
                let mut ranges = vec![Range::FULL; program.locals.len()];
                for _ in 0..PASSES {
                    let mut cx = Cx::new(program, longest, ranges, true, &done);
                    let _ = cx.alone(k, contract);
                    ranges = cx.ranges();
                }
                let alone = Cx::new(program, longest, ranges, false, &done).alone(k, contract);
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
}

impl<'a> Cx<'a> {
    fn new(program: &'a Program, longest: u64, ranges: Vec<Range>, quiet: bool, summaries: &'a [Option<Summary>]) -> Cx<'a> {
        let n = program.locals.len();
        Cx { program, quiet, longest, vals: vec![None; n], ranges, seen: vec![Seen::default(); n], root_max: vec![0; n], roots: Vec::new(), undo: Vec::new(), times: 1, bytes: 0, starts: program.starts().unwrap_or_default(), returned: Vec::new(), summaries }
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
    fn by_contract(&mut self, func: &Function, start: LocalId, contract: &FnContract, summary: &Summary, vals: &[Abs], args: &[Expr]) -> R<(Abs, Cost)> {
        for (i, ((abs, need), arg)) in vals.iter().zip(&contract.needs).zip(args).enumerate() {
            let param = self.program.locals.get(start as usize + i).map_or("", |l| l.name.as_str());
            match (need, abs) {
                (Need::Within(lo, hi), Abs::Int(got)) if got.lo < *lo || got.hi > *hi => {
                    let want = Range { lo: *lo, hi: *hi };
                    let fits = condition("x", want).unwrap_or_default();
                    self.fail(arg.at, &format!("函数 `{}` 要求参数 `{param}` 是{}，这里给的可能是{}", func.name, describe(want), describe(*got)), &format!("调用之前先把要传的数限制住：if {fits} {{ … }}（x 是要传进去的那个数）。本来就该收更宽的范围的话，改函数上的 requires"), ())?;
                }
                (Need::Max(max), abs) => {
                    if let Some(got) = widest(abs).filter(|got| got > max) {
                        self.fail(arg.at, &format!("函数 `{}` 的参数 `{param}` 最长 {}，这里给的文字可能有 {}", func.name, size(*max), size(got)), "把函数参数上的 max 调大，或者把读取的 max: 调小。带契约的函数只核对一次，它的账是按参数上写的最长长度算的", ())?;
                    }
                }
                _ => {}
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
            Ty::Never => Abs::Nothing,
            Ty::Bool | Ty::Unit | Ty::Finding | Ty::FsError | Ty::Listener | Ty::Proc => Abs::Plain,
        }
    }

    /// 值的样子要和类型对得上；对不上（类型检查过的程序里不会出现）就退回“什么都不知道”。
    fn fit(&self, abs: Abs, ty: &Ty) -> Abs {
        match (abs, ty) {
            (Abs::Nothing, _) => Abs::Nothing,
            (a @ Abs::Int(_), Ty::Int) | (a @ Abs::Str(_), Ty::Str) => a,
            (Abs::Plain, Ty::Bool | Ty::Unit | Ty::Finding | Ty::FsError | Ty::Listener | Ty::Proc) => Abs::Plain,
            (Abs::Opt(x), Ty::Option(t)) => Abs::Opt(Box::new(self.fit(*x, t))),
            (Abs::Res(x, e), Ty::Result(t, f)) => Abs::Res(Box::new(self.fit(*x, t)), Box::new(self.fit(*e, f))),
            (Abs::Tuple(items), Ty::Tuple(tys)) if items.len() == tys.len() => Abs::Tuple(items.into_iter().zip(tys).map(|(x, t)| self.fit(x, t)).collect()),
            (Abs::Seq(x, count), Ty::Seq(t)) => Abs::Seq(Box::new(self.fit(*x, t)), count),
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
        let (roots, undo) = (self.roots.len(), self.undo.len());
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
        let mark = self.roots.len();
        // 圈数最多多少；圈数如果是“某段文字的长度加一”，是哪个根的；循环变量如果自己当根，是谁、那串值背后是哪段文字。
        let (rounds, per, own): (u128, Option<LocalId>, Option<(LocalId, Text)>) = match iter {
            Iter::Range(lo, hi) => {
                let (l, c) = self.expr(lo)?;
                cost.add(&c);
                let (h, c) = self.expr(hi)?;
                cost.add(&c);
                let (l, h) = (Self::range_of(&l), Self::range_of(&h));
                const HINT: &str = "`..` 两头的数字都要有范围。直接写数字（for i in 0..10）；或者先把它限制住再循环：if n > 0 && n <= 100 { for i in 0..n { … } }";
                let rounds = if l.lo == i64::MIN {
                    self.fail(lo.at, "这个循环要转多少圈，算不出来：不知道它从多小的数开始", HINT, u128::MAX)?
                } else if h.hi == i64::MAX {
                    self.fail(hi.at, "这个循环要转多少圈，算不出来：不知道它到多大的数为止", HINT, u128::MAX)?
                } else {
                    (i128::from(h.hi) - i128::from(l.lo)).max(0) as u128
                };
                self.bind(pat, Some(&Abs::Int(Range { lo: l.lo, hi: h.hi.saturating_sub(1).max(l.lo) })));
                (rounds, None, None)
            }
            Iter::Each(seq) => {
                let (abs, c) = self.expr(seq)?;
                cost.add(&c);
                let (item, count) = match self.fit(abs, &seq.ty) {
                    Abs::Seq(item, count) => (*item, count),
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
        let (abs, mut cost) = self.inner(e)?;
        cost.add_fixed(NODE);
        Ok((self.fit(abs, &e.ty), cost))
    }

    /// 不含这个节点自己的那一步。
    fn inner(&mut self, e: &Expr) -> R<(Abs, Cost)> {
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
                        Abs::Int(if r.lo == i64::MIN { self.fail(e.at, OVERFLOW, OVERFLOW_HINT, Range::FULL)? } else { Range { lo: -r.hi, hi: -r.lo } })
                    }
                };
                (abs, cost)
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
                    BinOp::BitOr | BinOp::BitAnd | BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => Abs::Int(self.arith(*op, Self::range_of(&x), Self::range_of(&y), e.at, b.at)?),
                };
                (abs, cost)
            }
            ExprKind::Tuple(items) => {
                let (vals, cost) = self.all(items)?;
                (if vals.is_empty() { Abs::Plain } else { Abs::Tuple(vals) }, cost)
            }
            ExprKind::Block(b) => self.block(b)?,
            ExprKind::If(cond, then, other) => {
                let (_, mut cost) = self.expr(cond)?;
                let undo = self.undo.len();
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
                    let (roots, undo) = (self.roots.len(), self.undo.len());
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
            let (abs, inside) = self.by_contract(func, start, contract, summary, &vals, args)?;
            cost.add(&inside);
            return Ok((abs, cost));
        }
        let mark = self.roots.len();
        // 参数拿到值。传进来的文字要是从调用方的某个变量里切出来的，账还是记在那个变量头上；不是的话，参数自己当根。
        for (i, abs) in vals.into_iter().take(func.params as usize).enumerate() {
            self.set(start.saturating_add(i as LocalId), abs);
        }
        self.returned.push(None);
        let body = self.block(&func.body);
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
        if func.scans() && func != Func::SeqNth {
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
            Func::FsExists | Func::FindingPass | Func::FindingHit | Func::FindingSkipped | Func::StrIsEmpty | Func::ListenerLoopback => Abs::Plain,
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
        };
        Ok((abs, cost))
    }

    /// 两个范围里的数做一次运算，结果在什么范围里。会溢出、会除以零就报错。
    fn arith(&self, op: BinOp, x: Range, y: Range, whole: At, right: At) -> R<Range> {
        let (xl, xh, yl, yh) = (i128::from(x.lo), i128::from(x.hi), i128::from(y.lo), i128::from(y.hi));
        let (min, max) = (i128::from(i64::MIN), i128::from(i64::MAX));
        let corners = |f: fn(i128, i128) -> i128| {
            let all = [f(xl, yl), f(xl, yh), f(xh, yl), f(xh, yh)];
            (all.into_iter().min().unwrap_or(min), all.into_iter().max().unwrap_or(max))
        };
        let (lo, hi) = match op {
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
                    return self.fail(right, "除数可能是 0", "先判断再除：if n > 0 { … / n }；或者直接除以一个写明的数字", Range::FULL);
                }
                // 最小的那个负数除以 -1，结果装不下。
                if xl == min && yl <= -1 && yh >= -1 {
                    return self.fail(whole, OVERFLOW, OVERFLOW_HINT, Range::FULL);
                }
                if op == BinOp::Div {
                    corners(|a, b| a / b)
                } else {
                    // 余数的绝对值比除数小，符号跟着被除数。
                    let m = yl.abs().max(yh.abs()) - 1;
                    (if xl < 0 { -m } else { 0 }, if xh > 0 { m } else { 0 })
                }
            }
            BinOp::Or | BinOp::And | BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => return Ok(Range::FULL),
        };
        if lo < min || hi > max {
            return self.fail(whole, OVERFLOW, OVERFLOW_HINT, Range::FULL);
        }
        Ok(Range { lo: lo as i64, hi: hi as i64 })
    }

    /// 接下来的代码里 `cond` 是真（或假）：把能由它收窄的整数变量收窄。只管不可变的变量和写明的数字比大小。
    fn assume(&mut self, cond: &Expr, truth: bool) {
        let mut facts = Vec::new();
        self.facts(cond, truth, &mut facts);
        for (id, range) in facts {
            let Some(Some(Abs::Int(now))) = self.vals.get(id as usize) else { continue };
            // 和已经知道的范围没有重叠：这段代码走不到，不用管。
            let Some(narrowed) = now.meet(range) else { continue };
            let old = self.vals[id as usize].replace(Abs::Int(narrowed));
            self.undo.push((id, old));
        }
    }

    fn restore(&mut self, mark: usize) {
        while self.undo.len() > mark {
            if let Some((id, old)) = self.undo.pop() {
                self.vals[id as usize] = old;
            }
        }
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
                let (id, c, op) = match (&a.kind, self.constant(b), &b.kind, self.constant(a)) {
                    (ExprKind::Local(id), Some(c), _, _) => (*id, c, *op),
                    (_, _, ExprKind::Local(id), Some(c)) => (*id, c, flip(*op)),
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
        Abs::Opt(x) => texts(x, f),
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
