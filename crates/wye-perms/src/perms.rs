//! 核对程序用到的权限和契约声明的权限一样多。
//!
//! 输入只有核心表示。几丁在节点上独立得出同样的结论（`chitin`），所以这里不做任何“推导”：
//! 每一条都是对着核心表示能直接看出来的事。

use wye_core::ir::{At, Contract, Expr, ExprKind, Grant, Program};
use wye_core::rules::{self, Problem, MAX_OUTCOMES, MAX_PATHS};
use wye_core::stdlib::{Func, Need};
use wye_core::walk;
use wye_syntax::{Diag, Span};

use crate::card::{Card, Kind, Outcome};

type R<T> = Result<T, Diag>;

/// 权限检查。通过的话给出这项检查的卡片。在自己开的栈上跑，调用方的栈有多大都不会崩。
pub fn check(program: &Program) -> R<Card> {
    wye_syntax::stack::on_own_stack(|| check_on_this_stack(program))
}

/// 就在当前线程的栈上检查。
pub fn check_on_this_stack(program: &Program) -> R<Card> {
    let contract = &program.contract;
    rules::name(&program.name).map_err(|p| diag(program.at, p))?;
    helpers(program)?;
    if program.is_probe() {
        return pure(program).map(|()| Card::new(program, Vec::new()));
    }
    shape(contract)?;
    let mut seen = Seen { read: vec![false; contract.reads.len()], read_as_stat: vec![false; contract.reads.len()], stat: vec![false; contract.stats.len()], ports: false, procs: false, outcomes: Vec::new() };
    let mut first: Option<Diag> = None;
    walk::exprs(program, &mut |e| {
        if first.is_none() {
            if let ExprKind::Call(func, args) = &e.kind {
                first = call(program, *func, args, e.at, &mut seen).err();
            }
        }
    });
    if let Some(diag) = first {
        return Err(diag);
    }
    unused(contract, &seen)?;
    Ok(Card::new(program, seen.outcomes))
}

/// 函数什么都不碰，也不下结论：碰系统的调用、结论都只会出现在检查自己的程序体里，
/// 所以下面核对权限时，函数里面没有要看的东西。
fn helpers(program: &Program) -> R<()> {
    functions(&program.funcs)
}

/// 同一条规矩，只给一串函数：单独查一个模块时用（模块没有程序体，也没有契约）。
pub fn functions(funcs: &[wye_core::ir::Function]) -> R<()> {
    let mut first: Option<Diag> = None;
    for func in funcs {
        walk::exprs_in(&func.body, &mut |e| {
            if let (None, ExprKind::Call(f, _)) = (&first, &e.kind) {
                if f.needs().is_some() || f.concludes() {
                    let what = if f.concludes() { "函数里不能下结论" } else { "函数里不能碰系统" };
                    first = Some(Diag::new(span(e.at), format!("{what}：`{}` 里调用了 {}", func.name, f.name())).hint("函数只算给它的数据。读文件、看端口和进程、下结论都写在 check 里，把读到的内容当参数传给函数"));
                }
            }
        });
    }
    first.map_or(Ok(()), Err)
}

/// 探针什么都不碰：契约里没有权限，程序里没有碰系统的调用，也不下结论。
/// 内存预算只有用了数组的探针才写：别的探针什么都不占。
fn pure(program: &Program) -> R<()> {
    const HINT: &str = "探针只算给它的那几段文字，契约里只写 budget steps 和 total（用了数组的再写 bytes）。要看文件、端口、进程，写成 check";
    let c = &program.contract;
    let bytes = c.bytes.filter(|_| !program.uses_arrays());
    let grant = c.reads.iter().chain(&c.stats).map(|g| g.at).chain(c.ports).chain(c.procs).chain(bytes.map(|l| l.at)).min_by_key(|at| at.start);
    if let Some(at) = grant {
        return Err(Diag::new(span(at), "探针的契约里不能有这一项").hint(HINT));
    }
    let mut first = None;
    walk::exprs(program, &mut |e| {
        if let (None, ExprKind::Call(f, _)) = (&first, &e.kind) {
            if f.needs().is_some() || f.concludes() {
                first = Some(Diag::new(span(e.at), format!("探针里不能调用 {}", f.name())).hint(HINT));
            }
        }
    });
    first.map_or(Ok(()), Err)
}

/// 程序实际用到了什么。
struct Seen {
    /// `reads` 里的第几项被 `fs::read` 用到了。
    read: Vec<bool>,
    /// `reads` 里的第几项只被拿去看了属性。
    read_as_stat: Vec<bool>,
    stat: Vec<bool>,
    ports: bool,
    procs: bool,
    outcomes: Vec<Outcome>,
}

fn span(at: At) -> Span {
    Span { start: at.start, end: at.end }
}

fn diag(at: At, problem: Problem) -> Diag {
    Diag::new(span(at), problem.msg).hint(problem.hint)
}

/// 契约自己要合规矩：路径写法唯一，不多不重。
fn shape(c: &Contract) -> R<()> {
    let mut grants: Vec<&Grant> = c.reads.iter().chain(&c.stats).collect();
    grants.sort_by_key(|g| g.at.start);
    for g in &grants {
        // 只有 reads 里能写整个目录。
        let rule = if c.reads.iter().any(|r| std::ptr::eq(r, *g)) { rules::readable } else { rules::path };
        rule(&g.path).map_err(|p| diag(g.at, p))?;
    }
    if let Some(extra) = grants.get(MAX_PATHS) {
        return Err(Diag::new(span(extra.at), format!("契约里的路径太多：有 {} 个，最多 {MAX_PATHS} 个", grants.len())).hint("一项检查只查一件事。要看的文件多，就拆成几项检查"));
    }
    for s in &c.stats {
        if c.reads.iter().any(|r| r.path == s.path) {
            return Err(Diag::new(span(s.at), format!("\"{}\" 已经写在 reads 里了，stats 里不用再写", s.path)).hint("能读内容，就能看属性"));
        }
    }
    Ok(())
}

/// 一次调用：字面量参数确实是字面量，要的权限契约里确实有。
fn call(program: &Program, func: Func, args: &[Expr], at: At, seen: &mut Seen) -> R<()> {
    let c = &program.contract;
    let own = args.get(usize::from(func.method().is_some())..).unwrap_or(&[]);
    for (param, arg) in func.params().iter().zip(own) {
        if param.literal && !matches!(arg.kind, ExprKind::Str(_)) {
            return Err(not_literal(program, func, arg));
        }
    }
    // 上面核对过了：带字面量参数的函数，第一个参数就是那个字面量。
    let text = || match own.first().map(|a| (&a.kind, a.at)) {
        Some((ExprKind::Str(s), at)) => (s.as_str(), at),
        _ => ("", at),
    };
    match func.needs() {
        Some(need @ (Need::Read | Need::Dir)) => {
            let (path, at) = text();
            (if need == Need::Dir { rules::dir } else { rules::path })(path).map_err(|p| diag(at, p))?;
            if let Some(i) = c.reads.iter().position(|g| g.path == path) {
                seen.read[i] = true;
            } else if c.stats.iter().any(|g| g.path == path) {
                return Err(Diag::new(span(at), format!("契约只声明了看 \"{path}\" 的属性（stats），没有声明读它的内容")).hint(format!("要读内容，把契约里的 stats \"{path}\" 改成 reads \"{path}\"")));
            } else {
                return Err(Diag::new(span(at), format!("契约里没有声明读 \"{path}\"")).hint(undeclared("reads", path, &c.reads)));
            }
        }
        Some(Need::Stat) => {
            let (path, at) = text();
            rules::path(path).map_err(|p| diag(at, p))?;
            if let Some(i) = c.stats.iter().position(|g| g.path == path) {
                seen.stat[i] = true;
            } else if let Some(i) = c.reads.iter().position(|g| g.path == path) {
                seen.read_as_stat[i] = true;
            } else {
                let declared: Vec<Grant> = c.stats.iter().chain(&c.reads).cloned().collect();
                return Err(Diag::new(span(at), format!("契约里没有声明看 \"{path}\"")).hint(undeclared("stats", path, &declared)));
            }
        }
        Some(Need::Ports) if c.ports.is_none() => {
            return Err(Diag::new(span(at), "契约里没有声明看监听端口表").hint("在契约里加上 sees ports"));
        }
        Some(Need::Procs) if c.procs.is_none() => {
            return Err(Diag::new(span(at), "契约里没有声明看进程表").hint("在契约里加上 sees procs"));
        }
        Some(Need::Ports) => seen.ports = true,
        Some(Need::Procs) => seen.procs = true,
        None => {}
    }
    let outcome = match func {
        Func::FindingPass => Outcome { kind: Kind::Pass, message: String::new() },
        Func::FindingHit | Func::FindingSkipped => {
            let (message, at) = text();
            rules::message(message).map_err(|p| diag(at, p))?;
            Outcome { kind: if func == Func::FindingHit { Kind::Hit } else { Kind::Skipped }, message: message.to_string() }
        }
        _ => return Ok(()),
    };
    if !seen.outcomes.contains(&outcome) {
        if seen.outcomes.len() == MAX_OUTCOMES {
            return Err(Diag::new(span(at), format!("这项检查能给出的结论超过了 {MAX_OUTCOMES} 种")).hint("“走到了哪一种结论”是检查唯一能带出节点的信息，所以种数有上限。把几种情况合成一句话，或者拆成几项检查"));
        }
        seen.outcomes.push(outcome);
    }
    Ok(())
}

fn undeclared(clause: &str, path: &str, declared: &[Grant]) -> String {
    let add = format!("在契约里加上 {clause} \"{path}\"");
    if declared.is_empty() {
        return format!("{add}。程序要碰的每个文件都要在契约里写明");
    }
    let listed = declared.iter().map(|g| format!("\"{}\"", g.path)).collect::<Vec<_>>().join("、");
    format!("{add}。契约里现在写的是 {listed}；路径要一字不差")
}

fn not_literal(program: &Program, func: Func, arg: &Expr) -> Diag {
    let got = match &arg.kind {
        ExprKind::Local(id) => match program.locals.get(*id as usize) {
            Some(local) => format!("这里是变量 `{}`", local.name),
            None => "这里是一个变量".to_string(),
        },
        ExprKind::Call(..) => "这里是一次调用的结果".to_string(),
        _ => "这里是算出来的值".to_string(),
    };
    if func.needs().is_some() {
        Diag::new(span(arg.at), format!("路径只能直接写成字符串，{got}")).hint(format!("写成 {}。要看哪个文件必须一眼看得出来，而且和契约里写的一字不差；要按情况看不同的文件，就在每个分支里各写一次调用", func.usage()))
    } else {
        Diag::new(span(arg.at), format!("结论的说明只能直接写成字符串，{got}")).hint(format!("写成 {}。一项检查能说的话在写的时候就定死了，读到的内容不会出现在结论里；要按情况说不同的话，就在每个分支里各写一个结论", func.usage()))
    }
}

/// 契约里写了、程序却没用到的权限。报最靠前的那一个。
fn unused(c: &Contract, seen: &Seen) -> R<()> {
    const DROP: &str = "删掉这一项。契约是给人看的：写了用不到的权限，人会以为程序真的要用";
    let mut found: Vec<(At, Diag)> = Vec::new();
    for (i, g) in c.reads.iter().enumerate() {
        if seen.read[i] {
            continue;
        }
        let d = if seen.read_as_stat[i] {
            Diag::new(span(g.at), format!("契约声明了读 \"{}\" 的内容，程序却只看了它的属性", g.path)).hint(format!("把它从 reads 挪到 stats：stats \"{}\"。契约只写用得到的权限", g.path))
        } else {
            Diag::new(span(g.at), format!("契约声明了读 \"{}\"，程序却没有读它", g.path)).hint(DROP)
        };
        found.push((g.at, d));
    }
    for (i, g) in c.stats.iter().enumerate() {
        if !seen.stat[i] {
            found.push((g.at, Diag::new(span(g.at), format!("契约声明了看 \"{}\" 的属性，程序却没有看它", g.path)).hint(DROP)));
        }
    }
    if let (Some(at), false) = (c.ports, seen.ports) {
        found.push((at, Diag::new(span(at), "契约声明了 sees ports，程序却没有看监听端口表").hint(DROP)));
    }
    if let (Some(at), false) = (c.procs, seen.procs) {
        found.push((at, Diag::new(span(at), "契约声明了 sees procs，程序却没有看进程表").hint(DROP)));
    }
    match found.into_iter().min_by_key(|(at, _)| at.start) {
        Some((_, diag)) => Err(diag),
        None => Ok(()),
    }
}
