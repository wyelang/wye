//! 第二层：程序碰的东西和契约里写的一样多，说的话都是写死的。

use std::fmt;

use wye_core::ir::{Expr, ExprKind, Program};
use wye_core::rules::{self, MAX_OUTCOMES, MAX_PATHS};
use wye_core::stdlib::{Func, Need};
use wye_core::walk;

type R<T> = Result<T, String>;

/// 契约里的一项权限。
#[derive(PartialEq)]
enum Right<'a> {
    Read(&'a str),
    Stat(&'a str),
    /// 去掉这个文件的“其他用户可写”。只有修复有。
    Tighten(&'a str),
    /// 去掉这个文件的 SUID、SGID 位。只有修复有。
    Demote(&'a str),
    Ports,
    Procs,
}

impl fmt::Display for Right<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Right::Read(path) => write!(f, "读 {path}"),
            Right::Stat(path) => write!(f, "看 {path} 的属性"),
            Right::Tighten(path) => write!(f, "改 {path}"),
            Right::Demote(path) => write!(f, "去掉 {path} 的 SUID、SGID 位"),
            Right::Ports => f.write_str("看监听端口表"),
            Right::Procs => f.write_str("看进程表"),
        }
    }
}

pub fn check(p: &Program) -> R<()> {
    let c = &p.contract;
    rules::name(&p.name).map_err(|e| e.msg)?;
    // 函数什么都不碰，也不下结论：下面要核对的调用，只会出现在程序体里。
    for func in &p.funcs {
        let mut bad = None;
        walk::exprs_in(&func.body, &mut |e| match &e.kind {
            ExprKind::Call(f, _) if f.needs().is_some() || f.concludes() => bad = Some(format!("函数里调用了 {}", f.name())),
            _ => {}
        });
        bad.map_or(Ok(()), Err)?;
    }
    if p.is_probe() {
        return pure(p);
    }
    // 动作只有修复能声明，修复至少声明一个。
    if !p.is_fix() && c.acts().next().is_some() {
        return Err("只有修复的契约里能有动作".into());
    }
    if p.is_fix() && c.acts().next().is_none() {
        return Err("修复的契约里没有动作".into());
    }
    if c.reads.len() + c.stats.len() + c.tightens.len() + c.demotes.len() > MAX_PATHS {
        return Err(format!("契约里的路径超过了 {MAX_PATHS} 个"));
    }

    // 契约声明了哪些。同一个路径只能写一次，写在 reads 里就不用再写在 stats 里。
    let mut declared = Vec::new();
    for (i, g) in c.reads.iter().chain(&c.stats).enumerate() {
        // 整个目录只能写在 reads 里。
        if i < c.reads.len() { rules::readable(&g.path) } else { rules::path(&g.path) }.map_err(|e| e.msg)?;
        if c.reads.iter().chain(&c.stats).take(i).any(|h| h.path == g.path) {
            return Err(format!("契约里 {} 写了两次", g.path));
        }
        declared.push(if i < c.reads.len() { Right::Read(&g.path) } else { Right::Stat(&g.path) });
    }
    // 要改的文件另算一张表：同一个文件可以又看又改。
    for (i, g) in c.tightens.iter().enumerate() {
        rules::path(&g.path).map_err(|e| e.msg)?;
        if c.tightens[..i].iter().any(|h| h.path == g.path) {
            return Err(format!("契约里要改的 {} 写了两次", g.path));
        }
        declared.push(Right::Tighten(&g.path));
    }
    // 去掉 SUID、SGID 位的又是一张表。同一个文件一项修复里只做一种动作：撤回的凭据上，“改之前、改之后”各是各的。
    for (i, g) in c.demotes.iter().enumerate() {
        rules::path(&g.path).map_err(|e| e.msg)?;
        if c.demotes[..i].iter().any(|h| h.path == g.path) {
            return Err(format!("契约里要去掉 SUID、SGID 位的 {} 写了两次", g.path));
        }
        if c.tightens.iter().any(|h| h.path == g.path) {
            return Err(format!("契约里对 {} 写了两种动作", g.path));
        }
        declared.push(Right::Demote(&g.path));
    }
    declared.extend(c.ports.map(|_| Right::Ports));
    declared.extend(c.procs.map(|_| Right::Procs));

    // 程序用到了哪些。
    let mut used = vec![false; declared.len()];
    let mut outcomes: Vec<(Func, &str)> = Vec::new();
    let mut verdict = Ok(());
    // 函数里没有要核对的调用（上面查过了）。程序体里的每个调用，要知道它在不在循环里。
    walk::exprs_and_loops(&p.body, &mut |e, inside| {
        if let (Ok(()), ExprKind::Call(f, args)) = (&verdict, &e.kind) {
            verdict = call(*f, args, inside, &declared, &mut used, &mut outcomes);
        }
    });
    verdict?;
    // 声明了的都要用到：契约是人签字的依据，不能比程序宽。
    match used.iter().position(|u| !u) {
        Some(i) => Err(format!("契约里声明了{}，程序却没有用到", declared[i])),
        None => Ok(()),
    }
}

/// 探针什么都不碰，也不下结论。内存预算只有用了数组的探针才有。
fn pure(p: &Program) -> R<()> {
    let c = &p.contract;
    if !c.reads.is_empty() || !c.stats.is_empty() || c.acts().next().is_some() || c.ports.is_some() || c.procs.is_some() || (c.bytes.is_some() && !p.uses_arrays()) {
        return Err("探针的契约里只能有步数预算和 total（用了数组的还有内存预算）".into());
    }
    let mut bad = None;
    walk::exprs(p, &mut |e| match &e.kind {
        ExprKind::Call(f, _) if f.needs().is_some() || f.concludes() => bad = Some(format!("探针调用了 {}", f.name())),
        _ => {}
    });
    bad.map_or(Ok(()), Err)
}

fn call<'a>(f: Func, args: &'a [Expr], inside: bool, declared: &[Right], used: &mut [bool], outcomes: &mut Vec<(Func, &'a str)>) -> R<()> {
    // 要求写成字面量的参数（路径、结论的说明）确实是字面量。这种函数都不是方法，最多一个这样的参数：
    // 它是第几个参数，就看第几个实际参数。
    let mut text = "";
    if let Some(i) = f.params().iter().position(|p| p.literal) {
        if f.method().is_some() {
            return Err(format!("{} 是方法，不该有写成字面量的参数", f.name()));
        }
        match args.get(i).map(|a| &a.kind) {
            Some(ExprKind::Str(s)) => text = s,
            _ => return Err(format!("{} 的参数只能直接写成字符串", f.name())),
        }
    }
    if let Some(need) = f.needs() {
        match need {
            Need::Read | Need::Stat | Need::Tighten | Need::Demote => rules::path(text).map_err(|e| e.msg)?,
            Need::Dir => rules::dir(text).map_err(|e| e.msg)?,
            Need::Ports | Need::Procs => {}
        }
        let right = match need {
            // 目录和文件靠结尾的 / 区分，不会混。
            Need::Read | Need::Dir => Right::Read(text),
            Need::Stat => Right::Stat(text),
            Need::Tighten => Right::Tighten(text),
            Need::Demote => Right::Demote(text),
            Need::Ports => Right::Ports,
            Need::Procs => Right::Procs,
        };
        if let Some(i) = declared.iter().position(|d| *d == right) {
            // 动作一次执行里最多做一次：不在循环里，整个程序里只有一处。
            if need.acts() && inside {
                return Err(format!("{right}的动作写在了循环里"));
            }
            if need.acts() && used[i] {
                return Err(format!("{right}的动作写了两处"));
            }
            used[i] = true;
        } else if !(need == Need::Stat && declared.contains(&Right::Read(text))) {
            // 声明了读内容，就能看属性；但这不算“用到了读内容”。
            return Err(format!("契约里没有声明{right}"));
        }
    }
    if f.concludes() {
        if f != Func::FindingPass {
            rules::message(text).map_err(|e| e.msg)?;
        }
        if !outcomes.contains(&(f, text)) {
            outcomes.push((f, text));
        }
        if outcomes.len() > MAX_OUTCOMES {
            return Err(format!("结论超过了 {MAX_OUTCOMES} 种"));
        }
    }
    Ok(())
}
