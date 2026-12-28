//! S5 的验收：核心表示里的类型、权限、上界改动任何一处，几丁都拒绝。再加上随便改字节的包：只能是放行或拒绝，不能崩。

use std::path::Path;

use chitin::{admit, check, Layer};
use wye_core::cost::MAX_INPUT;
use wye_core::ir::{Block, Expr, ExprKind, FnContract, Grant, Invariant, Iter, Limit, LocalId, Need, Outside, Pat, Program, Promise, Proof, Rel, Stmt, What};
use wye_core::pack;
use wye_core::rules::HELD;
use wye_core::stdlib::Func;
use wye_core::ty::Ty;

fn examples() -> Vec<(String, Program)> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let mut out: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "wye"))
        .map(|p| (p.file_name().unwrap().to_string_lossy().into_owned(), wye_bounds::check_source(&std::fs::read_to_string(&p).unwrap(), None).unwrap().0))
        .collect();
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out
}

/// 程序里能改的东西。
enum Part<'a> {
    Ty(&'a mut Ty),
    Expr(&'a mut Expr),
    Pat(&'a mut Pat),
}

/// 走遍程序，对每个部分调用一次 `f`。
fn parts(p: &mut Program, f: &mut dyn FnMut(Part)) {
    p.locals.iter_mut().for_each(|l| f(Part::Ty(&mut l.ty)));
    for func in &mut p.funcs {
        f(Part::Ty(&mut func.ret));
        block(&mut func.body, f);
    }
    block(&mut p.body, f);
}

fn block(b: &mut Block, f: &mut dyn FnMut(Part)) {
    f(Part::Ty(&mut b.ty));
    for s in &mut b.stmts {
        match s {
            Stmt::Let { pat, init, else_ } => {
                f(Part::Pat(pat));
                expr(init, f);
                else_.iter_mut().for_each(|b| block(b, f));
            }
            Stmt::For { pat, iter, body, .. } => {
                f(Part::Pat(pat));
                match iter {
                    Iter::Range(lo, hi) => {
                        expr(lo, f);
                        expr(hi, f);
                    }
                    Iter::Each(e) => expr(e, f),
                }
                block(body, f);
            }
            Stmt::Assign { value, .. } | Stmt::Push { value, .. } => expr(value, f),
            Stmt::Put { index, value, .. } => {
                expr(index, f);
                expr(value, f);
            }
            Stmt::Expr(e) => expr(e, f),
        }
    }
    b.tail.iter_mut().for_each(|e| expr(e, f));
}

fn expr(e: &mut Expr, f: &mut dyn FnMut(Part)) {
    f(Part::Ty(&mut e.ty));
    f(Part::Expr(e));
    match &mut e.kind {
        ExprKind::Call(_, items) | ExprKind::Invoke(_, items) | ExprKind::Make(_, items) | ExprKind::Tuple(items) | ExprKind::Array(items) => items.iter_mut().for_each(|i| expr(i, f)),
        ExprKind::Field(inner, _) | ExprKind::Unary(_, inner) | ExprKind::Return(inner) | ExprKind::Index(_, inner) => expr(inner, f),
        ExprKind::Binary(_, a, b) => {
            expr(a, f);
            expr(b, f);
        }
        ExprKind::Block(b) => block(b, f),
        ExprKind::If(cond, then, other) => {
            expr(cond, f);
            block(then, f);
            other.iter_mut().for_each(|e| expr(e, f));
        }
        ExprKind::Match(subject, arms) => {
            expr(subject, f);
            for arm in arms {
                f(Part::Pat(&mut arm.pat));
                arm.guard.iter_mut().for_each(|g| expr(g, f));
                expr(&mut arm.body, f);
            }
        }
        ExprKind::Int(_) | ExprKind::Str(_) | ExprKind::Bool(_) | ExprKind::Local(_) | ExprKind::Lend(_) | ExprKind::Break | ExprKind::Continue => {}
    }
}

/// 对每个部分试一次 `change`；它改了（返回真）就把改过的程序给出来，然后还原，接着试下一个部分。
fn each_change(p: &Program, change: &dyn Fn(Part) -> bool) -> Vec<Program> {
    let mut out = Vec::new();
    for target in 0.. {
        let (mut copy, mut at, mut changed) = (p.clone(), 0, false);
        parts(&mut copy, &mut |part| {
            if at == target {
                changed = change(part);
            }
            at += 1;
        });
        if target >= at {
            break;
        }
        if changed {
            out.push(copy);
        }
    }
    out
}

fn probe() -> Program {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/probes/auth_line.wye");
    wye_bounds::check_source(&std::fs::read_to_string(path).unwrap(), None).unwrap().0
}

/// 探针：几丁照样从头核对，而且它装不进程序包。
#[test]
fn a_probe_is_checked_like_anything_else_but_never_shipped() {
    let p = probe();
    let admitted = check(p.clone()).unwrap();
    assert_eq!(admitted.steps(), wye_bounds::measure(&p).unwrap().steps);
    assert!(pack::encode(&p).is_none());
    let refuse = |what: &str, layer: Layer, f: &dyn Fn(&mut Program)| {
        let mut p = p.clone();
        f(&mut p);
        assert_eq!(check(p).expect_err(what).layer, layer, "{what}");
    };
    let at = Default::default();
    refuse("说自己是检查", Layer::Types, &|p| p.ret = Ty::Finding);
    refuse("换一种返回类型", Layer::Types, &|p| p.ret = Ty::option(Ty::Str));
    refuse("返回的不是数据", Layer::Types, &|p| p.ret = Ty::seq(Ty::Str));
    refuse("没有参数", Layer::Types, &|p| p.params.clear());
    refuse("多一个参数", Layer::Types, &|p| p.params.push(9));
    refuse("上限是零", Layer::Types, &|p| p.params[0] = 0);
    refuse("上限太大", Layer::Types, &|p| p.params[0] = u64::MAX);
    refuse("参数不是文字", Layer::Types, &|p| p.locals[0].ty = Ty::Int);
    refuse("参数能改", Layer::Types, &|p| p.locals[0].mutable = true);
    refuse("输入放长，步数不改", Layer::Bounds, &|p| p.params[0] *= 2);
    refuse("步数少给一步", Layer::Bounds, &|p| p.contract.steps.as_mut().unwrap().value = admitted.steps() - 1);
    refuse("要了一个文件", Layer::Perms, &|p| p.contract.reads.push(Grant { path: "/etc/passwd".into(), at }));
    refuse("要了进程表", Layer::Perms, &|p| p.contract.procs = Some(at));
    refuse("悄悄碰了系统", Layer::Perms, &|p| {
        let look = Expr { ty: Ty::Bool, at, kind: ExprKind::Call(Func::FsExists, vec![Expr { ty: Ty::Str, at, kind: ExprKind::Str("/etc/passwd".into()) }]) };
        p.body.stmts.insert(0, Stmt::Let { pat: Pat::Wild, init: look, else_: None });
    });
    // 每一个写着的类型换掉，都拒。
    for other in [Ty::Int, Ty::Bool, Ty::Str, Ty::Unit, Ty::Never, Ty::Finding, Ty::option(Ty::Str), Ty::seq(Ty::Str)] {
        for changed in each_change(&p, &|part| match part {
            Part::Ty(t) if *t != other => {
                *t = other.clone();
                true
            }
            _ => false,
        }) {
            assert_eq!(check(changed).expect_err("改了类型").layer, Layer::Types);
        }
    }
    // 检查不能有参数。
    for (name, mut p) in examples() {
        p.params.push(9);
        assert!(pack::encode(&p).is_none());
        assert_eq!(check(p).expect_err(&name).layer, Layer::Types);
    }
}

fn fixes() -> Vec<(String, Program)> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/fixes");
    let mut out: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "wye"))
        .map(|p| (p.file_name().unwrap().to_string_lossy().into_owned(), wye_bounds::check_source(&std::fs::read_to_string(&p).unwrap(), None).unwrap().0))
        .collect();
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out
}

/// 模式里取的变量，`from` 号的换成 `to` 号。
fn rebind(p: &mut Pat, from: LocalId, to: LocalId) {
    match p {
        Pat::Bind(id) if *id == from => *id = to,
        Pat::Variant(_, items) | Pat::Tuple(items) | Pat::Or(items) => items.iter_mut().for_each(|i| rebind(i, from, to)),
        _ => {}
    }
}

/// 多动一次手，回执交代得清清楚楚（真的改了，就带着回执离开）。这一句从源程序编出来，再接到 `q` 的最前面——
/// 那里手里还没有别的回执，所以多出来的只有“多动了一次手”这一件事。`q` 不能有函数（变量表里程序体的排在最前面）。
fn extra(q: &mut Program, call: &str, path: &str) {
    let clause = if call == "fs::demote" { "demotes" } else { "tightens" };
    let source = format!("fix t() -> Outcome {clause} \"{path}\" budget steps 300 total {{ match {call}(\"{path}\") {{ Ok(Some(c)) => {{ return Outcome::done(c, \"多改了一处\"); }} Ok(None) => {{}} Err(_) => {{}} }} Outcome::nothing(\"n\") }}");
    let (donor, ..) = wye_bounds::check_source(&source, None).unwrap();
    assert!(q.funcs.is_empty() && donor.locals.len() == 1);
    let id = q.locals.len() as LocalId;
    q.locals.push(donor.locals[0].clone());
    let mut stmt = donor.body.stmts[0].clone();
    let Stmt::Expr(e) = &mut stmt else { panic!("{stmt:?}") };
    expr(e, &mut |part| match part {
        Part::Pat(p) => rebind(p, 0, id),
        Part::Expr(Expr { kind: ExprKind::Local(l), .. }) => *l = id,
        _ => {}
    });
    q.body.stmts.insert(0, stmt);
}

/// S15、S18 的验收（几丁这一侧）：修复能动什么、动几次、在哪里动、改了以后怎么交代，改动任何一处都拒。
#[test]
fn damaging_a_fix_is_refused() {
    let all = fixes();
    assert_eq!(all.len(), 3);
    let at = Default::default();
    let text = |s: &str| Expr { ty: Ty::Str, at, kind: ExprKind::Str(s.into()) };
    let acted = || Ty::result(Ty::option(Ty::Change), Ty::FsError);
    // 动一次手，结果整个丢掉。
    let quietly = |path: &str| Stmt::Let { pat: Pat::Wild, init: Expr { ty: acted(), at, kind: ExprKind::Call(Func::FsTighten, vec![text(path)]) }, else_: None };
    for (name, p) in &all {
        let admitted = check(p.clone()).unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_eq!(admitted.steps(), wye_bounds::measure(p).unwrap().steps, "{name}");
        // 打成包是版本 6，读回来还是它，几丁照样放行；说自己是上一版的包不收。
        let bytes = pack::encode(p).unwrap();
        assert!(bytes.starts_with(b"WYE\0\x06"), "{name}");
        assert_eq!(pack::encode(&pack::decode(&bytes).unwrap()).unwrap(), bytes, "{name}");
        assert!(admit(&bytes).unwrap().program().is_fix());
        let mut older = bytes.clone();
        older[4] = 5;
        assert!(admit(&older).is_err(), "{name}");
        let refuse = |what: &str, layer: Layer, said: &str, f: &dyn Fn(&mut Program)| {
            let mut q = p.clone();
            f(&mut q);
            let e = check(q).expect_err(what);
            assert!(e.layer == layer && e.to_string().contains(said), "{name}: {what}: {e}");
        };
        // 这项修复做的是哪一种动作：头一处是哪个文件，用的是哪个函数。
        let demoting = p.contract.tightens.is_empty();
        let (call, other_call) = if demoting { ("fs::demote", "fs::tighten") } else { ("fs::tighten", "fs::demote") };
        let first = p.contract.acts().next().unwrap().1.path.clone();
        fn list(q: &mut Program, demoting: bool) -> &mut Vec<Grant> {
            if demoting {
                &mut q.contract.demotes
            } else {
                &mut q.contract.tightens
            }
        }
        // 换个身份。
        refuse("说自己是检查", Layer::Types, "", &|q| q.ret = Ty::Finding);
        refuse("说自己是检查，连契约里的动作也去掉", Layer::Types, "", &|q| {
            q.ret = Ty::Finding;
            q.contract.tightens.clear();
            q.contract.demotes.clear();
        });
        refuse("说自己是探针", Layer::Types, "", &|q| q.ret = Ty::Bool);
        refuse("带一个参数", Layer::Types, "", &|q| q.params.push(9));
        // 契约和程序不一样多。
        refuse("契约里不写动作", Layer::Perms, "", &|q| {
            q.contract.tightens.clear();
            q.contract.demotes.clear();
        });
        refuse("契约里多写一个动作", Layer::Perms, "契约里声明了改 /etc/shadow，程序却没有用到", &|q| q.contract.tightens.push(Grant { path: "/etc/shadow".into(), at }));
        refuse("契约里多写一个去掉特殊位的动作", Layer::Perms, "契约里声明了去掉 /usr/bin/su 的 SUID、SGID 位，程序却没有用到", &|q| q.contract.demotes.push(Grant { path: "/usr/bin/su".into(), at }));
        refuse("契约里同一个动作写两遍", Layer::Perms, "写了两次", &|q| list(q, demoting).push(Grant { path: first.clone(), at }));
        refuse("契约里同一个文件写两种动作", Layer::Perms, "写了两种动作", &|q| list(q, !demoting).push(Grant { path: first.clone(), at }));
        refuse("契约里换一个文件", Layer::Perms, "契约里没有声明", &|q| list(q, demoting)[0].path = "/etc/shadow".into());
        refuse("契约里写整个目录", Layer::Perms, "不能以 / 结尾", &|q| list(q, demoting)[0].path = "/etc/".into());
        refuse("契约里绕一下", Layer::Perms, "`..`", &|q| list(q, demoting)[0].path = "/etc/../etc/shadow".into());
        refuse("把动作挪到 stats 里", Layer::Perms, "", &|q| {
            let moved = list(q, demoting).remove(0);
            q.contract.stats.push(moved);
        });
        refuse("契约里把动作换成另一种", Layer::Perms, "契约里没有声明", &|q| {
            let moved = list(q, demoting).remove(0);
            list(q, !demoting).push(moved);
        });
        // 多动手。回执都交代得清清楚楚，多出来的只有那一次动手：拦它的是权限那一层。
        refuse("动没声明的文件", Layer::Perms, "契约里没有声明改 /etc/shadow", &|q| extra(q, "fs::tighten", "/etc/shadow"));
        refuse("去掉没声明的文件的特殊位", Layer::Perms, "契约里没有声明去掉 /usr/bin/su 的 SUID、SGID 位", &|q| extra(q, "fs::demote", "/usr/bin/su"));
        refuse("同一个动作多做一次", Layer::Perms, "写了两处", &|q| extra(q, call, &first));
        refuse("对同一个文件做另一种动作", Layer::Perms, "契约里没有声明", &|q| extra(q, other_call, &first));
        refuse("路径不是字面量", Layer::Perms, "只能直接写成字符串", &|q| {
            extra(q, "fs::tighten", "/etc/shadow");
            q.contract.tightens.push(Grant { path: "/etc/shadow".into(), at });
            let mut done = false;
            block(&mut q.body, &mut |part| {
                if let (false, Part::Expr(Expr { kind: ExprKind::Call(Func::FsTighten, args), .. })) = (done, part) {
                    args[0] = Expr { ty: Ty::Str, at, kind: ExprKind::Call(Func::StrTrim, vec![text("/etc/shadow")]) };
                    done = true;
                }
            });
            assert!(done);
        });
        refuse("在循环里多做", Layer::Perms, "写在了循环里", &|q| {
            let int = |n| Expr { ty: Ty::Int, at, kind: ExprKind::Int(n) };
            extra(q, "fs::tighten", "/etc/shadow");
            q.contract.tightens.push(Grant { path: "/etc/shadow".into(), at });
            let body = Block { stmts: vec![q.body.stmts.remove(0)], tail: None, ty: Ty::Unit };
            q.body.stmts.insert(0, Stmt::For { pat: Pat::Wild, iter: Iter::Range(int(0), int(1000)), body, at });
        });
        // 多动一次手，声明也补上了：这是另一项修复，两层都过得去——上面几条被拒，不是因为接上去的那一句本身有毛病。
        let mut more = p.clone();
        extra(&mut more, "fs::tighten", "/etc/shadow");
        more.contract.tightens.push(Grant { path: "/etc/shadow".into(), at });
        more.contract.steps.as_mut().unwrap().value += 1000;
        check(more).unwrap_or_else(|e| panic!("{name}: {e}"));
        // 动了手，结果整个丢掉：回执没有交代。
        refuse("动了手不看结果", Layer::Types, "`_`", &|q| {
            q.contract.tightens.push(Grant { path: "/etc/shadow".into(), at });
            q.body.stmts.insert(0, quietly("/etc/shadow"));
        });
        // 换掉结论。
        refuse("混进检查的结论", Layer::Types, "修复里不能用 Finding::pass", &|q| {
            q.body.stmts.insert(0, Stmt::Let { pat: Pat::Wild, init: Expr { ty: Ty::Finding, at, kind: ExprKind::Call(Func::FindingPass, Vec::new()) }, else_: None });
        });
        // 步数少给一步。
        refuse("步数少给一步", Layer::Bounds, "", &|q| q.contract.steps.as_mut().unwrap().value = admitted.steps() - 1);

        // ── 说的和做的不一样：每一处挨个改 ──
        let each = |what: &str, said: &str, change: &dyn Fn(Part) -> bool| {
            let made = each_change(p, change);
            assert!(!made.is_empty(), "{name}: {what}：没有可改的地方");
            for q in made {
                let e = check(q).expect_err(what);
                assert!(e.layer == Layer::Types && e.to_string().contains(said), "{name}: {what}: {e}");
            }
        };
        // 改了，却说不用改、说没改成：回执没有人交代（有的地方先看出来的是“几条路的交代不一样”）。
        for quiet in [Func::OutcomeNothing, Func::OutcomeFailed] {
            each("改了却不认", "交代", &|part| match part {
                Part::Expr(Expr { kind: ExprKind::Call(f @ (Func::OutcomeDone | Func::OutcomeReverted), args), .. }) => {
                    *f = quiet;
                    args.remove(0);
                    true
                }
                _ => false,
            });
        }
        // 没改，却说改了、说改回去了：拿不出回执。
        for loud in [Func::OutcomeDone, Func::OutcomeReverted] {
            each("没改却说改了", "", &|part| match part {
                Part::Expr(Expr { kind: ExprKind::Call(f @ (Func::OutcomeNothing | Func::OutcomeFailed), _), .. }) => {
                    *f = loud;
                    true
                }
                _ => false,
            });
        }
        // 同一份回执交代两次。
        each("一份回执用两次", "已经交出去了，这里又用了一次", &|part| match part {
            Part::Expr(Expr { kind: ExprKind::Call(Func::OutcomeDone | Func::OutcomeReverted, args), .. }) if matches!(args[0].kind, ExprKind::Local(_)) => {
                let twice = vec![args[0].clone(), args[0].clone()];
                args[0] = Expr { ty: Ty::Change, at, kind: ExprKind::Call(Func::ChangeWith, twice) };
                true
            }
            _ => false,
        });
        // 拿到回执的地方写成 `_`。
        each("用 _ 丢掉回执", "", &|part| match part {
            Part::Pat(pat) => {
                fn wipe(p: &mut Pat, locals: &[wye_core::ir::Local]) -> bool {
                    match p {
                        Pat::Bind(id) if locals[*id as usize].ty.once() => {
                            *p = Pat::Wild;
                            true
                        }
                        Pat::Variant(_, items) => items.iter_mut().any(|i| wipe(i, locals)),
                        _ => false,
                    }
                }
                wipe(pat, &p.locals)
            }
            _ => false,
        });
        // 放回执的变量说成可变的；说成别的类型；塞进元组。
        let once: Vec<usize> = (0..p.locals.len()).filter(|i| p.locals[*i].ty.once()).collect();
        assert!(!once.is_empty(), "{name}");
        for i in once {
            refuse("回执放进可变的变量", Layer::Types, "可变的", &|q| q.locals[i].mutable = true);
            refuse("回执说成整数", Layer::Types, "", &|q| q.locals[i].ty = Ty::Int);
            refuse("回执塞进元组", Layer::Types, "", &|q| q.locals[i].ty = Ty::Tuple(vec![q.locals[i].ty.clone(), Ty::Int]));
        }
        // “改了”换成“改回去了”：回执照样交代了，几丁放行——可这是另一个程序，卡片上不是那句话，指纹也就变了。
        // 换说明也一样。
        for swap in [true, false] {
            let mut other = p.clone();
            parts(&mut other, &mut |part| {
                if let Part::Expr(Expr { kind: ExprKind::Call(f @ Func::OutcomeDone, args), .. }) = part {
                    if swap {
                        *f = Func::OutcomeReverted;
                    } else {
                        args[1].kind = ExprKind::Str("别的话".into());
                    }
                }
            });
            check(other.clone()).unwrap_or_else(|e| panic!("{name}: {e}"));
            assert_ne!(pack::encode(&other).unwrap(), bytes, "{name}");
        }
    }
    // 两份回执并成一份的地方，少并一份。
    let (name, two) = all.iter().find(|(_, p)| p.contract.tightens.len() == 2).unwrap();
    let dropped = each_change(two, &|part| match part {
        Part::Expr(e) => match &mut e.kind {
            ExprKind::Call(Func::ChangeWith, args) => {
                let kept = args.remove(0);
                *e = kept;
                true
            }
            _ => false,
        },
        _ => false,
    });
    assert_eq!(dropped.len(), 1, "{name}");
    for q in dropped {
        let e = check(q).expect_err("少并一份回执");
        assert!(e.layer == Layer::Types && e.to_string().contains("交代不一样"), "{name}: {e}");
    }
    // 检查里动手：每个样例都试一遍，一个都不放行；带着契约里的动作也不行。
    for (name, p) in examples() {
        let mut q = p.clone();
        q.body.stmts.insert(0, quietly("/etc/shadow"));
        assert_eq!(check(q.clone()).expect_err(&name).layer, Layer::Types, "{name}");
        q.contract.tightens.push(Grant { path: "/etc/shadow".into(), at });
        assert_eq!(check(q).expect_err(&name).layer, Layer::Types, "{name}");
        for demotes in [false, true] {
            let mut q = p.clone();
            list_of(&mut q, demotes).push(Grant { path: "/etc/shadow".into(), at });
            assert!(pack::encode(&q).is_none(), "{name}");
            let e = check(q).expect_err(&name);
            assert!(e.layer == Layer::Perms && e.to_string().contains("只有修复的契约里能有动作"), "{name}: {e}");
        }
        // 检查说自己是修复：它给的是检查的结论。
        let mut q = p.clone();
        q.ret = Ty::Outcome;
        assert_eq!(check(q).expect_err(&name).layer, Layer::Types, "{name}");
    }
    // 探针也一样。
    let mut q = probe();
    q.body.stmts.insert(0, quietly("/etc/shadow"));
    assert_eq!(check(q).expect_err("探针里动手").layer, Layer::Types);
    // 函数里动手、下结论：回执和结论只能在修复自己的程序体里，类型那一层就拦住了。
    let source = "fn quiet(line: Str) -> Bool { line.is_empty() }\nfix t() -> Outcome tightens \"/etc/a\" budget steps 300 total { if quiet(\"x\") { return Outcome::nothing(\"n\"); } match fs::tighten(\"/etc/a\") { Ok(Some(c)) => Outcome::done(c, \"d\"), Ok(None) => Outcome::nothing(\"m\"), Err(_) => Outcome::failed(\"f\") } }";
    let (with_fn, ..) = wye_bounds::check_source(source, None).unwrap();
    check(with_fn.clone()).unwrap();
    let mut q = with_fn.clone();
    q.funcs[0].body.stmts.insert(0, quietly("/etc/a"));
    let e = check(q).expect_err("函数里动手");
    assert!(e.layer == Layer::Types && e.to_string().contains("修复的程序体"), "{e}");
    let mut q = with_fn;
    q.funcs[0].body.stmts.insert(0, Stmt::Let { pat: Pat::Wild, init: Expr { ty: Ty::Outcome, at, kind: ExprKind::Call(Func::OutcomeNothing, vec![text("d")]) }, else_: None });
    let e = check(q).expect_err("函数里下结论");
    assert!(e.layer == Layer::Types && e.to_string().contains("修复的程序体"), "{e}");
}

fn list_of(q: &mut Program, demotes: bool) -> &mut Vec<Grant> {
    if demotes {
        &mut q.contract.demotes
    } else {
        &mut q.contract.tightens
    }
}

/// 把程序里写着的每一个类型，挨个换成别的每一种：一个都不放行。
#[test]
fn changing_any_type_is_refused() {
    let others = [Ty::Int, Ty::Bool, Ty::Str, Ty::Unit, Ty::Never, Ty::Finding, Ty::Outcome, Ty::Change, Ty::option(Ty::Change), Ty::result(Ty::option(Ty::Change), Ty::FsError), Ty::FsError, Ty::Listener, Ty::Proc, Ty::option(Ty::Int), Ty::option(Ty::Str), Ty::result(Ty::Str, Ty::FsError), Ty::result(Ty::Int, Ty::FsError), Ty::seq(Ty::Str), Ty::seq(Ty::Listener), Ty::seq(Ty::Tuple(vec![Ty::Str, Ty::result(Ty::Str, Ty::FsError)])), Ty::Tuple(vec![Ty::Str, Ty::result(Ty::Str, Ty::FsError)]), Ty::Tuple(vec![Ty::Str, Ty::Str]), Ty::array(Ty::Str, 7), Ty::array(Ty::Str, 8), Ty::array(Ty::Int, 7), Ty::option(Ty::array(Ty::Str, 7)), Ty::option(Ty::array(Ty::Str, 8)), Ty::Param(b'T'), Ty::option(Ty::Param(b'T')), Ty::Tuple(vec![Ty::Str, Ty::Param(b'T')])];
    let mut tried = 0;
    // 修复也在里面：回执、结论的类型换成别的，别的类型换成回执、结论。
    for (name, p) in examples().into_iter().chain(fixes()) {
        for other in &others {
            for changed in each_change(&p, &|part| match part {
                Part::Ty(t) if t != other => {
                    *t = other.clone();
                    true
                }
                _ => false,
            }) {
                tried += 1;
                let refusal = check(changed).expect_err(&name);
                assert_eq!(refusal.layer, Layer::Types, "{name}: {refusal}");
            }
        }
    }
    assert!(tried > 5_000, "{tried}");
}

/// 泛型只在写程序的一侧：到几丁手里的程序里不该还有类型参数。留着的，写不进程序包，直接交给几丁也被拒。
#[test]
fn a_type_parameter_left_in_a_program_is_refused() {
    let (name, p) = examples().into_iter().find(|(name, _)| name.starts_with("14_")).unwrap();
    assert!(pack::encode(&p).is_some());
    // 函数交出来的类型、变量的类型、表达式的类型：哪里留着都不行。
    let mut tried = 0;
    for changed in each_change(&p, &|part| match part {
        Part::Ty(t) if *t == Ty::Str => {
            *t = Ty::Param(b'T');
            true
        }
        Part::Ty(t) if *t == Ty::option(Ty::Str) => {
            *t = Ty::option(Ty::Param(b'T'));
            true
        }
        _ => false,
    }) {
        tried += 1;
        let refusal = check(changed).expect_err(&name);
        assert_eq!(refusal.layer, Layer::Types, "{name}: {refusal}");
    }
    assert!(tried > 20, "{tried}");
    for slot in 0..3 {
        let mut changed = p.clone();
        match slot {
            0 => changed.funcs[0].ret = Ty::option(Ty::Param(b'T')),
            1 => changed.locals[0].ty = Ty::Param(b'T'),
            _ => changed.ret = Ty::Param(b'T'),
        }
        assert!(pack::encode(&changed).is_none(), "{slot}");
        assert_eq!(check(changed).expect_err(&name).layer, Layer::Types, "{slot}");
    }
    // 变量表里留着类型参数，几丁说得出是怎么回事。
    let mut changed = p.clone();
    changed.locals[0].ty = Ty::Param(b'T');
    assert!(check(changed).unwrap_err().to_string().contains("类型参数"));
}

/// 契约里的权限去掉、加上、互换，程序里的路径换掉：一个都不放行。
#[test]
fn changing_any_permission_is_refused() {
    let refused = |name: &str, p: Program| {
        let refusal = check(p).expect_err(name);
        assert_eq!(refusal.layer, Layer::Perms, "{name}: {refusal}");
    };
    let tried = std::cell::Cell::new(0);
    let one = |name: &str, p: &Program, edit: &dyn Fn(&mut Program)| {
        let mut copy = p.clone();
        edit(&mut copy);
        if copy != *p {
            tried.set(tried.get() + 1);
            refused(name, copy);
        }
    };
    let grant = |path: &str| Grant { path: path.into(), at: Default::default() };
    for (name, p) in examples() {
        for i in 0..p.contract.reads.len() {
            one(&name, &p, &|p| drop(p.contract.reads.remove(i)));
            one(&name, &p, &|p| {
                let g = p.contract.reads.remove(i);
                p.contract.stats.push(g);
            });
            one(&name, &p, &|p| p.contract.reads.push(p.contract.reads[i].clone()));
            one(&name, &p, &|p| p.contract.stats.push(p.contract.reads[i].clone()));
            one(&name, &p, &|p| p.contract.reads[i].path += "x");
            // 目录变成同名的文件，文件变成同名的目录。
            one(&name, &p, &|p| {
                let path = &mut p.contract.reads[i].path;
                *path = path.strip_suffix('/').map_or(format!("{path}/"), str::to_string);
            });
        }
        for i in 0..p.contract.stats.len() {
            one(&name, &p, &|p| drop(p.contract.stats.remove(i)));
            one(&name, &p, &|p| {
                let g = p.contract.stats.remove(i);
                p.contract.reads.push(g);
            });
            one(&name, &p, &|p| p.contract.stats[i].path.insert(1, 'x'));
        }
        one(&name, &p, &|p| p.contract.reads.push(grant("/etc/other")));
        one(&name, &p, &|p| p.contract.stats.push(grant("/etc/other")));
        one(&name, &p, &|p| p.contract.ports = if p.contract.ports.is_some() { None } else { Some(Default::default()) });
        one(&name, &p, &|p| p.contract.procs = if p.contract.procs.is_some() { None } else { Some(Default::default()) });
        // 每一次碰系统的调用里写着的路径。（别处长得像路径的文字只是拿来比的，比如 14 里的 "/tmp"。）
        for changed in each_change(&p, &|part| match part {
            Part::Expr(Expr { kind: ExprKind::Call(f, args), .. }) if f.needs().is_some() => match args.first_mut() {
                Some(Expr { kind: ExprKind::Str(s), .. }) => {
                    *s = "/etc/shadow-".into();
                    true
                }
                _ => false,
            },
            _ => false,
        }) {
            tried.set(tried.get() + 1);
            refused(&name, changed);
        }
        // 每一次碰系统的调用，把路径换成算出来的。
        for changed in each_change(&p, &|part| match part {
            Part::Expr(Expr { kind: ExprKind::Call(f, args), .. }) if f.needs().is_some() && !args.is_empty() => {
                let path = args[0].clone();
                args[0] = Expr { ty: Ty::Str, kind: ExprKind::Call(Func::StrTrim, vec![path]), at: Default::default() };
                true
            }
            _ => false,
        }) {
            tried.set(tried.get() + 1);
            refused(&name, changed);
        }
    }
    assert!(tried.get() > 90, "{}", tried.get());
}

/// 带函数的程序：调用指到别处、变量的段划错、函数多了少了换了位置、函数里碰系统或者下结论，一个都不放行。
#[test]
fn damaging_a_function_is_refused() {
    let (_, p) = examples().into_iter().find(|(name, _)| name.starts_with("14_")).unwrap();
    // 核心表示里被调用的排在前面：field、has_option 谁也不调用，hardened 调用 has_option。
    assert_eq!(p.funcs.iter().map(|f| f.name.as_str()).collect::<Vec<_>>(), ["field", "has_option", "hardened"]);
    assert!(check(p.clone()).is_ok());
    let refused = |what: &str, p: Program, layer: Layer, why: &str| {
        let refusal = check(p).expect_err(what);
        assert!(refusal.layer == layer && refusal.msg.contains(why), "{what}: {refusal}");
    };
    // 每一处调用，改成调用别的每一个函数（包括不存在的）：参数对不上、调用了自己或者排在后面的、有函数没人调用了。
    let mut tried = 0;
    for other in 0..5u32 {
        for changed in each_change(&p, &|part| match part {
            Part::Expr(Expr { kind: ExprKind::Invoke(k, _), .. }) if *k != other => {
                *k = other;
                true
            }
            _ => false,
        }) {
            tried += 1;
            assert_eq!(check(changed).expect_err("换了调用的函数").layer, Layer::Types);
        }
    }
    // 程序里一共 7 处调用：check 里 4 处（field 两次、hardened 两次），hardened 里 3 处。每处有 4 个别的去处。
    assert_eq!(tried, 7 * 4);
    // 自己调用自己、调用排在后面的，说得出是为什么。
    let mut q = p.clone();
    q.funcs.swap(1, 2);
    refused("两个函数换了位置", q, Layer::Types, "只能调用排在前面的");
    // 每个函数的变量个数、参数个数多一个少一个：和变量表对不上，或者有变量落到了别人的段里。
    for k in 0..p.funcs.len() {
        for by in [1u32, u32::MAX] {
            let mut q = p.clone();
            q.funcs[k].locals = q.funcs[k].locals.wrapping_add(by);
            assert_eq!(check(q).expect_err("变量个数").layer, Layer::Types, "{k}");
            let mut q = p.clone();
            q.funcs[k].params = q.funcs[k].params.wrapping_add(by);
            assert_eq!(check(q).expect_err("参数个数").layer, Layer::Types, "{k}");
        }
    }
    // 少一个函数、多一个没人调用的函数。
    let mut q = p.clone();
    q.funcs.pop();
    assert_eq!(check(q).expect_err("少一个函数").layer, Layer::Types);
    let mut q = p.clone();
    q.funcs.push(q.funcs[0].clone());
    assert_eq!(check(q).expect_err("多一个函数").layer, Layer::Types);
    let mut q = p.clone();
    q.funcs.clear();
    assert_eq!(check(q).expect_err("没有函数").layer, Layer::Types);
    // 函数里碰系统：哪怕契约里声明了也不行。函数里下结论也不行。
    let text = |s: &str| Expr { ty: Ty::Str, kind: ExprKind::Str(s.into()), at: Default::default() };
    let mut q = p.clone();
    q.contract.stats.push(Grant { path: "/etc/fstab".into(), at: Default::default() });
    let tail = q.funcs[1].body.tail.as_mut().unwrap();
    assert_eq!(tail.kind, ExprKind::Bool(false));
    tail.kind = ExprKind::Call(Func::FsExists, vec![text("/etc/fstab")]);
    refused("函数里碰系统", q, Layer::Perms, "函数里调用了 fs::exists");
    let mut q = p.clone();
    q.funcs[1].body.stmts.insert(0, Stmt::Let { pat: Pat::Wild, init: Expr { ty: Ty::Finding, kind: ExprKind::Call(Func::FindingHit, vec![text("x")]), at: Default::default() }, else_: None });
    refused("函数里下结论", q, Layer::Perms, "函数里调用了 Finding::hit");
}

/// 函数的契约：写得不成样子的（第一层拒）、守不住的（第三层拒），一个都不放行。
/// 写宽了但还守得住的是另一个守规矩的程序：照样放行，上界也一样。
#[test]
fn damaging_a_function_contract_is_refused() {
    let (_, p) = examples().into_iter().find(|(name, _)| name.starts_with("15_")).unwrap();
    // 被调用的排在前面：days 调用 field。
    assert_eq!(p.funcs.iter().map(|f| f.name.as_str()).collect::<Vec<_>>(), ["field", "days"]);
    let contracts: Vec<FnContract> = p.funcs.iter().map(|f| f.contract.clone().unwrap()).collect();
    assert_eq!(contracts[0].needs, [Need::Max(32 << 10), Need::Within(0, 8)]);
    assert_eq!((contracts[0].ensures, &contracts[1].needs[..]), (None, &[Need::Max(32 << 10)][..]));
    assert_eq!(contracts[1].ensures.map(|e| (e.lo, e.hi)), Some((-1, 99999)));
    let ok = check(p.clone()).unwrap();
    assert!(pack::encode(&p).unwrap().starts_with(b"WYE\0\x02"));

    let with = |edit: &dyn Fn(&mut [FnContract; 2])| {
        let mut q = p.clone();
        let mut both = [contracts[0].clone(), contracts[1].clone()];
        edit(&mut both);
        let [field, days] = both;
        (q.funcs[0].contract, q.funcs[1].contract) = (Some(field), Some(days));
        check(q)
    };
    let refused = |what: &str, edit: &dyn Fn(&mut [FnContract; 2]), layer: Layer, why: &str| {
        let refusal = with(edit).expect_err(what);
        assert!(refusal.layer == layer && refusal.msg.contains(why), "{what}: {refusal}");
    };
    let promise = |lo, hi| Some(Promise { lo, hi, at: Default::default() });

    // 写得不成样子：要求和参数不一样多、对不上参数的类型、范围是空的或者什么都没限制、长度是 0 或者超过上限。
    refused("多一条要求", &|c| c[0].needs.push(Need::Any), Layer::Types, "不一样多");
    refused("少一条要求", &|c| _ = c[0].needs.pop(), Layer::Types, "不一样多");
    refused("没有要求", &|c| c[1].needs.clear(), Layer::Types, "不一样多");
    refused("文字没有写最长多少", &|c| c[0].needs[0] = Need::Any, Layer::Types, "没有写最长多少");
    refused("文字上写范围", &|c| c[0].needs[0] = Need::Within(0, 8), Layer::Types, "不成样子");
    refused("整数上写长度", &|c| c[0].needs[1] = Need::Max(64), Layer::Types, "不成样子");
    refused("范围是空的", &|c| c[0].needs[1] = Need::Within(8, 0), Layer::Types, "不成样子");
    refused("范围什么都没限制", &|c| c[0].needs[1] = Need::Within(i64::MIN, i64::MAX), Layer::Types, "不成样子");
    refused("长度是 0", &|c| c[1].needs[0] = Need::Max(0), Layer::Types, "不成样子");
    refused("长度超过上限", &|c| c[1].needs[0] = Need::Max(MAX_INPUT + 1), Layer::Types, "不成样子");
    refused("交出来的不是整数，却有保证", &|c| c[0].ensures = promise(0, 1), Layer::Types, "对结果的保证不成样子");
    refused("保证是空的", &|c| c[1].ensures = promise(1, 0), Layer::Types, "对结果的保证不成样子");
    refused("保证什么都没说", &|c| c[1].ensures = promise(i64::MIN, i64::MAX), Layer::Types, "对结果的保证不成样子");
    // 什么都没说的契约不算契约：这样的函数只有不带契约那一种写法。
    let text = "fn twice(n: Int) -> Int requires n >= 0 && n <= 9 { n + n } check t() -> Finding budget steps 100 total { if twice(4) > 0 { } Finding::pass() }";
    let (mut q, _, _) = wye_bounds::check_source(text, None).unwrap();
    assert!(check(q.clone()).is_ok());
    q.funcs[0].contract.as_mut().unwrap().needs[0] = Need::Any;
    let refusal = check(q).expect_err("什么都没说");
    assert!(refusal.layer == Layer::Types && refusal.msg.contains("什么都没有说"), "{refusal}");

    // 守不住的：保证比算出来的窄；要求比调用的地方给的窄；收的文字比给的短。
    refused("保证的上头窄了", &|c| c[1].ensures = promise(-1, 99998), Layer::Bounds, "不在它保证的范围里");
    refused("保证的下头窄了", &|c| c[1].ensures = promise(0, 99999), Layer::Bounds, "不在它保证的范围里");
    refused("要求窄了：check 里给的是 0", &|c| c[0].needs[1] = Need::Within(1, 8), Layer::Bounds, "不满足它的要求");
    refused("要求窄了：days 里给的是 1", &|c| c[0].needs[1] = Need::Within(0, 0), Layer::Bounds, "不满足它的要求");
    refused("field 收的文字短了", &|c| c[0].needs[0] = Need::Max((32 << 10) - 1), Layer::Bounds, "不满足它的要求");
    refused("days 收的文字短了", &|c| c[1].needs[0] = Need::Max(1 << 10), Layer::Bounds, "不满足它的要求");
    // days 说自己收得了 64K，它里面却把这段文字交给只收 32K 的 field。
    refused("days 收的比 field 长", &|c| c[1].needs[0] = Need::Max(64 << 10), Layer::Bounds, "不满足它的要求");

    // 写宽了、还守得住：是另一个程序，但同样守规矩，上界一步不差。
    for (what, edit) in [
        ("保证写宽了", (&|c: &mut [FnContract; 2]| c[1].ensures = promise(-5, 100_000)) as &dyn Fn(&mut [FnContract; 2])),
        ("要求写宽了", &|c| c[0].needs[1] = Need::Within(-3, 1000)),
        ("field 收得更长", &|c| c[0].needs[0] = Need::Max(64 << 10)),
        ("去掉保证", &|c| c[1].ensures = None),
    ] {
        let admitted = with(edit).unwrap_or_else(|r| panic!("{what}: {r}"));
        assert_eq!((admitted.steps(), admitted.bytes()), (ok.steps(), ok.bytes()), "{what}");
    }
    // 把契约全去掉：函数改成在每个调用的地方各算一遍。这个程序里两种算法是同一个数；包退回到不带契约的版本。
    let mut q = p.clone();
    q.funcs.iter_mut().for_each(|f| f.contract = None);
    assert!(pack::encode(&q).unwrap().starts_with(b"WYE\0\x01"));
    let bare = check(q).unwrap();
    assert_eq!((bare.steps(), bare.bytes()), (ok.steps(), ok.bytes()));
}

/// 公理（S16）：函数体在程序外面的函数。它只有一种样子，哪里不对都拒；它说的步数是照着记的；
/// 只有探针里能有，也装不进程序包——外面的代码到不了节点上。
#[test]
fn damaging_an_axiom_is_refused() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/probes/allow_line.wye");
    let (p, _, bounds) = wye_bounds::check_source(&std::fs::read_to_string(path).unwrap(), None).unwrap();
    assert_eq!(p.axioms().map(|(k, f)| (k, f.name.as_str(), f.outside)).collect::<Vec<_>>(), [(0, "host_bits", Some(Outside { steps: 200, max: None }))]);
    let contract = p.funcs[0].contract.clone().unwrap();
    assert_eq!((&contract.needs[..], contract.ensures.map(|e| (e.lo, e.hi))), (&[Need::Max(4 << 10)][..], Some((-1, 128))));
    let admitted = check(p.clone()).unwrap();
    assert_eq!((admitted.steps(), bounds.steps(), bounds.budget_steps()), (574, 574, 600));
    assert!(pack::encode(&p).is_none());

    let with = |f: &dyn Fn(&mut Program)| {
        let mut q = p.clone();
        f(&mut q);
        check(q)
    };
    let refuse = |what: &str, layer: Layer, why: &str, f: &dyn Fn(&mut Program)| {
        let refusal = with(f).expect_err(what);
        assert!(refusal.layer == layer && refusal.msg.contains(why), "{what}: {refusal}");
    };
    let at = Default::default();
    // 样子不对。
    refuse("没有契约", Layer::Types, "却没有契约", &|p| p.funcs[0].contract = None);
    refuse("带着函数体", Layer::Types, "却带着函数体", &|p| p.funcs[0].body.tail = Some(Box::new(Expr { ty: Ty::Int, at, kind: ExprKind::Int(0) })));
    refuse("函数体里有一句话", Layer::Types, "却带着函数体", &|p| p.funcs[0].body.stmts.push(Stmt::Expr(Expr { ty: Ty::Unit, at, kind: ExprKind::Block(Block { stmts: Vec::new(), tail: None, ty: Ty::Unit }) })));
    refuse("函数体的类型不是空的", Layer::Types, "却带着函数体", &|p| p.funcs[0].body.ty = Ty::Int);
    refuse("一步都不记", Layer::Types, "步数不对", &|p| p.funcs[0].outside = Some(Outside { steps: 0, max: None }));
    refuse("记得太多", Layer::Types, "步数不对", &|p| p.funcs[0].outside = Some(Outside { steps: 1_000_001, max: None }));
    refuse("名字不是小写的", Layer::Types, "只能有小写字母", &|p| p.funcs[0].name = "Host_bits".into());
    refuse("名字里有路径", Layer::Types, "只能有小写字母", &|p| p.funcs[0].name = "std::process::exit".into());
    refuse("名字是空的", Layer::Types, "只能有小写字母", &|p| p.funcs[0].name.clear());
    refuse("名字太长", Layer::Types, "太长", &|p| p.funcs[0].name = "a".repeat(65));
    refuse("文字参数没有写最长多少", Layer::Types, "没有写最长多少", &|p| p.funcs[0].contract.as_mut().unwrap().needs[0] = Need::Any);
    refuse("保证的范围是空的", Layer::Types, "对结果的保证不成样子", &|p| p.funcs[0].contract.as_mut().unwrap().ensures = Some(Promise { lo: 1, hi: 0, at }));
    // 交出来的值里有文字，就得写着最长多少：后面几层是照这个数算的。没有文字的不许写。
    for ret in [Ty::Str, Ty::option(Ty::Str), Ty::Tuple(vec![Ty::Int, Ty::Str])] {
        refuse("交出文字却没说多长", Layer::Types, "却没有写最长多少", &|p| {
            p.funcs[0].ret = ret.clone();
            p.funcs[0].contract.as_mut().unwrap().ensures = None;
        });
    }
    refuse("没有文字却说了多长", Layer::Types, "里没有文字，却写了最长多少", &|p| p.funcs[0].outside = Some(Outside { steps: 200, max: Some(8) }));
    // 改成一个普通的函数：那就得有函数体，而且交出来的得是它说的类型。
    refuse("不说自己是公理", Layer::Types, "", &|p| p.funcs[0].outside = None);

    // 步数是照着记的：公理贵一步，最坏的步数就多一步；贵到超过预算就拒。
    let dearer = |steps: u64| with(&|p| p.funcs[0].outside = Some(Outside { steps, max: None }));
    assert_eq!(dearer(201).unwrap().steps(), 575);
    assert_eq!(dearer(226).unwrap().steps(), 600);
    assert_eq!(dearer(227).unwrap_err().layer, Layer::Bounds);
    assert_eq!(dearer(1).unwrap().steps(), 375);
    refuse("预算少给一步", Layer::Bounds, "", &|p| p.contract.steps.as_mut().unwrap().value = 573);
    // 给它的文字可能有 4K：它只收得了 4K 少一个字节，就拒。收得更长的、不带保证的，是另一个程序，同样放行。
    refuse("收的文字短了", Layer::Bounds, "不满足它的要求", &|p| p.funcs[0].contract.as_mut().unwrap().needs[0] = Need::Max((4 << 10) - 1));
    assert_eq!(with(&|p| p.funcs[0].contract.as_mut().unwrap().needs[0] = Need::Max(8 << 10)).unwrap().steps(), 574);
    assert_eq!(with(&|p| p.funcs[0].contract.as_mut().unwrap().ensures = None).unwrap().steps(), 574);

    // 交出文字的公理（S17）：最长多少是照着算的，改它等于改账。
    let cut = "axiom fn head(t: Str max 64) -> Str max 8 budget steps 5;
        probe p(line: Str max 64) -> Bool budget steps 11 total { head(line).starts_with(\"x\") }";
    let (q, ..) = wye_bounds::check_source(cut, None).unwrap();
    // 方法 1、调用 1、参数 1、文字 1、公理 5 是 9 步，扫 63 + 8 + 1 粒：9 步零 72 粒，进成 11 步。少给一步就拒。
    assert_eq!(check(q.clone()).unwrap().steps(), 11);
    let mut less = q.clone();
    less.contract.steps.as_mut().unwrap().value = 10;
    assert_eq!(check(less).unwrap_err().layer, Layer::Bounds);
    let text = |max: Option<u64>| {
        let mut r = q.clone();
        r.funcs[0].outside = Some(Outside { steps: 5, max });
        check(r)
    };
    for (max, why) in [(None, "却没有写最长多少"), (Some(0), "最长多少写得不对"), (Some((1 << 20) + 1), "最长多少写得不对")] {
        let refusal = text(max).expect_err(why);
        assert!(refusal.layer == Layer::Types && refusal.msg.contains(why), "{refusal}");
    }
    // 扫的字节是照它算的：9 步之外是 63 + 最长多少 + 1 粒。说到 64 字节还是 11 步，65 字节就是 12 步，超了预算。
    assert_eq!(text(Some(1)).unwrap().steps(), 11);
    assert_eq!(text(Some(64)).unwrap().steps(), 11);
    assert_eq!(text(Some(65)).unwrap_err().layer, Layer::Bounds);
    // 数组还是交不出来：和别的函数一样，交出来的得是数据。
    let mut r = q.clone();
    r.funcs[0].ret = Ty::Array(Box::new(Ty::Str), 2);
    let refusal = check(r).expect_err("数组");
    assert!(refusal.layer == Layer::Types && refusal.msg.contains("不是数据"), "{refusal}");

    // 两条公理不能同名：执行的一方是照名字去找外面那段代码的。
    let two = "axiom fn first(n: Int) -> Bool budget steps 3; axiom fn second(n: Int) -> Bool budget steps 4;
        probe p(line: Str max 8) -> Bool budget steps 100 total { if line.is_empty() { first(1) } else { second(2) } }";
    let (mut q, ..) = wye_bounds::check_source(two, None).unwrap();
    assert!(check(q.clone()).is_ok());
    q.funcs[1].name = "first".into();
    let refusal = check(q).expect_err("同名");
    assert!(refusal.layer == Layer::Types && refusal.msg.contains("有两条公理都叫 first"), "{refusal}");
    // 最多 8 条。第九个本来是个带契约的普通函数，函数体里没有自己的变量：把它改成公理。
    let axioms: String = (0..8).map(|k| format!("axiom fn a{k}(n: Int) -> Bool budget steps 5; ")).collect();
    let calls: String = (0..9).map(|k| format!("if a{k}({k}) {{ return {k}; }} ")).collect();
    let nine = format!("{axioms} fn a8(n: Int) -> Bool requires n >= 0 && n <= 9 {{ n > 3 }} probe p(line: Str max 8) -> Int budget steps 400 total {{ if line.is_empty() {{ return -1; }} {calls} 9 }}");
    let (mut q, ..) = wye_bounds::check_source(&nine, None).unwrap();
    assert!(check(q.clone()).is_ok());
    let last = q.funcs.iter().position(|f| f.name == "a8").unwrap();
    (q.funcs[last].outside, q.funcs[last].body) = (Some(Outside { steps: 5, max: None }), Block { stmts: Vec::new(), tail: None, ty: Ty::Unit });
    let refusal = check(q).expect_err("九条");
    assert!(refusal.layer == Layer::Types && refusal.msg.contains("公理超过了 8 条"), "{refusal}");

    // 检查和修复里不许有公理：把样例里每个带函数的程序的头一个函数说成公理，都拒；也打不成包。
    let mut seen = 0;
    for (name, mut q) in examples().into_iter().chain(fixes()) {
        if q.funcs.is_empty() {
            continue;
        }
        q.funcs[0].outside = Some(Outside { steps: 5, max: None });
        assert!(pack::encode(&q).is_none(), "{name}");
        let refusal = check(q).expect_err(&name);
        assert!(refusal.layer == Layer::Types && refusal.msg.contains("公理只能用在探针里"), "{name}: {refusal}");
        seen += 1;
    }
    assert!(seen >= 3, "{seen}");
}

/// 程序带着的理由不是可信的：拿掉、改动、挪地方、多带一条，都拒。说的是同一回事的另一种写法照样放行。
#[test]
fn damaging_a_proof_is_refused() {
    let (_, p) = examples().into_iter().find(|(name, _)| name.starts_with("16_")).unwrap();
    // 只有一条：`hi - lo` 不小于 0。到那里记下的关系依次是 lo >= 1、hi <= 65535、hi >= lo、lo >= 1024，用的是第三条。
    assert_eq!(p.proofs.iter().map(|q| (q.what, q.mu, q.terms.clone())).collect::<Vec<_>>(), [(What::Lower, 1, vec![(2, 1)])]);
    let ok = check(p.clone()).unwrap();
    // 带着理由的程序是版本 3 的包；理由在包里，读出来一条不差。
    let package = pack::encode(&p).unwrap();
    assert!(package.starts_with(b"WYE\0\x03"));
    assert_eq!(pack::decode(&package).unwrap().proofs, p.proofs);

    let with = |edit: &dyn Fn(&mut Vec<Proof>)| {
        let mut q = p.clone();
        edit(&mut q.proofs);
        check(q)
    };
    let refused = |what: &str, edit: &dyn Fn(&mut Vec<Proof>), why: &str| {
        let refusal = with(edit).expect_err(what);
        assert!(refusal.layer == Layer::Bounds && refusal.msg.contains(why), "{what}: {refusal}");
    };
    // 没有理由，或者理由说明不了：那个减法可能溢出。
    refused("拿掉", &|q| q.clear(), "");
    refused("不用任何关系", &|q| q[0].terms.clear(), "");
    refused("换一条关系", &|q| q[0].terms[0].0 = 0, "");
    refused("说成是上界", &|q| q[0].what = What::Upper, "");
    refused("说成是圈数", &|q| q[0].what = What::Span, "");
    refused("挪到后一个表达式上", &|q| q[0].node += 1, "");
    refused("挪到前一个表达式上", &|q| q[0].node -= 1, "");
    // 写得不成样子。
    refused("式子的乘数是 0", &|q| q[0].mu = 0, "乘数是 0");
    refused("关系的乘数是 0", &|q| q[0].terms[0].1 = 0, "乘数是 0");
    refused("用到还没有的关系", &|q| q[0].terms[0].0 = 4, "还不知道的关系");
    refused("同一条关系用两回", &|q| q[0].terms.push((2, 1)), "没有按先后排");
    refused("重复的", &|q| q.push(q[0].clone()), "没有按先后排，或者有重复的");
    refused("指到程序外面", &|q| q.push(Proof { node: u32::MAX, ..q[0].clone() }), "不在程序里");
    // 多带一条没有人查的。
    refused("多带一条", &|q| q.push(Proof { what: What::Requires(0), ..q[0].clone() }), "没有用上");
    refused("多带一条在别处", &|q| q.insert(0, Proof { node: 0, ..q[0].clone() }), "");
    // 两边同乘一个数，说的是同一回事：放行，上界一步不差。
    let doubled = with(&|q| (q[0].mu, q[0].terms[0].1) = (2, 2)).unwrap();
    assert_eq!((doubled.steps(), doubled.bytes()), (ok.steps(), ok.bytes()));
    // 乘数给大了，说明的是一个松一些的下界（不小于 -65534）：它是对的，也够用，所以同样放行。
    let looser = with(&|q| q[0].terms[0].1 = 2).unwrap();
    assert_eq!((looser.steps(), looser.bytes()), (ok.steps(), ok.bytes()));
    // 改过的包也一样：理由表在包的最后，最后一个字节是那个乘数。改成 2 还是那条松一些的理由；改成 0 就不成样子了。
    let mut damaged = package.clone();
    *damaged.last_mut().unwrap() = 2;
    assert_eq!(admit(&damaged).unwrap().steps(), ok.steps());
    *damaged.last_mut().unwrap() = 0;
    assert!(admit(&damaged).is_err());
    // 把理由从包里整个去掉的办法是重新打一个不带理由的包：那是版本 0，几丁拒在那个减法上。
    let mut bare = p.clone();
    bare.proofs.clear();
    let bare = pack::encode(&bare).unwrap();
    assert!(bare.starts_with(b"WYE\0\0"));
    assert_eq!(admit(&bare).unwrap_err().layer, Layer::Bounds);
}

/// 一项读 `/etc/x` 的检查，读进来以后是 `body`。找好理由的。
fn reading(body: &str) -> Program {
    let text = format!("check t() -> Finding reads \"/etc/x\" budget steps 100_000, bytes 1K total {{ let Ok(text) = fs::read(\"/etc/x\", max: 1K) else {{ return Finding::skipped(\"读不了\"); }}; {body} Finding::pass() }}");
    wye_bounds::check_source(&text, None).unwrap().0
}

/// 不变式和理由一样不是可信的：说得紧了、挂错了地方、多带一条、进循环的理由不对，都拒。
#[test]
fn damaging_an_invariant_is_refused() {
    // 变量依次是 text、n、count、i。count 最多加 n 次；除数 n - count + 1 不是 0，靠的是不变式 count - i <= 0。
    // 进循环时记下的关系：n >= 0、n <= 100、count <= 0、0 <= count；不变式进循环凭的是第 2 条。
    let p = reading("let Some(n) = text.trim().parse_int() else { return Finding::skipped(\"不是数字\"); }; if n < 0 || n > 100 { return Finding::skipped(\"不合适\"); } let mut count = 0; for i in 0..n { if i > 3 { count += 1; } } if 100 / (n - count + 1) > 5 { return Finding::hit(\"多\"); }");
    assert!(p.moving);
    assert_eq!(p.invariants.iter().map(|v| (v.terms.clone(), v.constant, v.mu, v.by.clone())).collect::<Vec<_>>(), [(vec![(2, 1), (3, -1)], 0, 1, vec![(2, 1)])]);
    assert_eq!(p.proofs.iter().map(|q| (q.what, q.mu, q.terms.clone())).collect::<Vec<_>>(), [(What::Lower, 1, vec![(HELD, 1)])]);
    let ok = check(p.clone()).unwrap();
    // 关系里算上了可变变量的程序是版本 7 的包；不变式在包的最后，读出来一条不差。
    let package = pack::encode(&p).unwrap();
    assert!(package.starts_with(b"WYE\0\x07"));
    let read = pack::decode(&package).unwrap();
    assert_eq!((read.moving, &read.invariants, &read.proofs), (true, &p.invariants, &p.proofs));

    let with = |edit: &dyn Fn(&mut Program)| {
        let mut q = p.clone();
        edit(&mut q);
        check(q)
    };
    let refused = |what: &str, edit: &dyn Fn(&mut Program), why: &str| {
        let refusal = with(edit).expect_err(what);
        assert!(refusal.layer == Layer::Bounds && refusal.msg.contains(why), "{what}: {refusal}");
    };
    // 说得紧了（count + 1 <= i）；进循环的理由不对。
    refused("说得紧了", &|q| q.invariants[0].constant = 1, "进循环的时候不一定成立");
    refused("count 的系数改成 2", &|q| q.invariants[0].terms[0].1 = 2, "进循环的时候不一定成立");
    refused("不凭任何关系", &|q| q.invariants[0].by.clear(), "进循环的时候不一定成立");
    refused("式子乘了 2", &|q| q.invariants[0].mu = 2, "进循环的时候不一定成立");
    refused("凭一条没有的关系", &|q| q.invariants[0].by[0].0 = 9, "还不知道的关系");
    refused("凭它自己", &|q| q.invariants[0].by[0].0 = HELD, "还不知道的关系");
    refused("乘数是 0", &|q| q.invariants[0].by[0].1 = 0, "乘数是 0");
    refused("式子的乘数是 0", &|q| q.invariants[0].mu = 0, "乘数是 0");
    // 进得去、守不住：count <= 0；2 × count <= i。
    refused("去掉循环变量", &|q| _ = q.invariants[0].terms.pop(), "转一圈以后不一定还成立");
    refused("加得比循环变量快", &|q| (q.invariants[0].terms[0].1, q.invariants[0].by[0].1) = (2, 2), "转一圈以后不一定还成立");
    // 说得松了（count <= i + 1、count <= 2 × i）：两件事都成立，出了循环不够用。
    refused("说得松了", &|q| q.invariants[0].constant = -1, "");
    refused("循环变量的系数改成 -2", &|q| q.invariants[0].terms[1].1 = -2, "");
    // 挂错了地方：那里不是循环，理由找不到它。
    refused("挪到后一个表达式上", &|q| q.invariants[0].node += 1, "还不知道的关系");
    refused("挪到前一个表达式上", &|q| q.invariants[0].node -= 1, "");
    refused("指到程序外面", &|q| q.invariants[0].node = u32::MAX, "不在程序里");
    // 写得不成样子。
    refused("各项没有排好", &|q| q.invariants[0].terms.swap(0, 1), "写得不成样子");
    refused("系数是 0", &|q| q.invariants[0].terms[0].1 = 0, "写得不成样子");
    // 变量 0 是读进来的文字：不可变的文字变量在式子里代表它有多少字节（S22），所以这一条写得成样子，只是不成立。
    refused("说的是文字的长度", &|q| q.invariants[0].terms[0].0 = 0, "进循环的时候不一定成立");
    // 别的变量不行。这个程序多一个 Bool 变量 `many`（变量依次是 text、n、many、count、i），不变式改成说它。
    let other = reading("let Some(n) = text.trim().parse_int() else { return Finding::skipped(\"不是数字\"); }; if n < 0 || n > 100 { return Finding::skipped(\"不合适\"); } let many = n > 50; let mut count = 0; for i in 0..n { if i > 3 && many { count += 1; } } if 100 / (n - count + 1) > 5 { return Finding::hit(\"多\"); }");
    assert_eq!(other.invariants.iter().map(|v| v.terms.clone()).collect::<Vec<_>>(), [vec![(3, 1), (4, -1)]]);
    assert!(check(other.clone()).is_ok());
    let mut about_a_bool = other;
    about_a_bool.invariants[0].terms[0].0 = 2;
    let refusal = check(about_a_bool).expect_err("说的不是整数变量");
    assert!(refusal.layer == Layer::Bounds && refusal.msg.contains("写得不成样子"), "{refusal}");
    refused("说的变量不在程序里", &|q| q.invariants[0].terms[1].0 = 99, "写得不成样子");
    refused("一项都没有", &|q| q.invariants[0].terms.clear(), "写得不成样子");
    refused("重复的", &|q| q.invariants.push(q.invariants[0].clone()), "没有按先后排，或者有重复的");
    // 多带一条没有人用的（i >= 0：进得去，也守得住）。
    let idle = Invariant { terms: vec![(3, -1)], by: Vec::new(), ..p.invariants[0].clone() };
    refused("多带一条", &|q| q.invariants.push(idle.clone()), "第 1 条不变式没有用上");
    refused("多带一条，排在前面", &|q| q.invariants.insert(0, idle.clone()), "没有按先后排");
    // “关系里算不算可变的变量”拨到另一边；算上了却什么都不带。
    refused("不算可变的变量", &|q| q.moving = false, "不能带不变式");
    refused("不算可变的变量，不变式也去掉", &|q| (q.moving, q.invariants) = (false, Vec::new()), "不是一次式子");
    refused("不变式去掉", &|q| q.invariants.clear(), "还不知道的关系");
    refused("什么都不带", &|q| (q.invariants, q.proofs) = (Vec::new(), Vec::new()), "一条理由也没有带");
    // 两边同乘一个数，说的是同一回事：放行，上界一步不差。
    let doubled = with(&|q| (q.invariants[0].mu, q.invariants[0].by[0].1) = (2, 2)).unwrap();
    assert_eq!((doubled.steps(), doubled.bytes()), (ok.steps(), ok.bytes()));
    // 改过的包也一样：不变式表在包的最后，最后一个字节是进循环那条理由的乘数。改成 2 还说得通
    // （count - 2 × count 是 -count，count 不会是负数）；改成 0 就不成样子了。
    let mut damaged = package.clone();
    *damaged.last_mut().unwrap() = 2;
    assert_eq!(admit(&damaged).unwrap().steps(), ok.steps());
    *damaged.last_mut().unwrap() = 0;
    assert!(admit(&damaged).is_err());
    // 什么都不带、也不算可变变量的同一个程序：老版本的包，拒在那个除法上。
    let mut bare = p.clone();
    (bare.moving, bare.invariants, bare.proofs) = (false, Vec::new(), Vec::new());
    let bare = pack::encode(&bare).unwrap();
    assert!(bare.starts_with(b"WYE\0\0"));
    assert_eq!(admit(&bare).unwrap_err().layer, Layer::Bounds);
}

/// 不变式过了一句赋值还成立，也要带理由：拿掉、改动、挪地方，都拒。一条不变式只靠“自己过了赋值还成立”不算用上了。
#[test]
fn damaging_what_keeps_an_invariant_is_refused() {
    // 变量依次是 text、seen、line。关系：seen <= 0、0 <= seen（进循环就作废了），条件成立的那一支里 seen <= 2。
    // 不变式 seen - 3 <= 0；`seen + 1` 上的理由说它过了这一句还成立（凭第 2 条）；除数不小于 1 凭的是它。
    const COUNT: &str = "if seen < 3 && line.is_empty() { seen += 1; } } if 100 / (4 - seen) > 30 { return Finding::hit(\"多\"); }";
    let p = reading(&format!("let mut seen = 0; for line in text.lines() {{ {COUNT}"));
    assert_eq!(p.invariants.iter().map(|v| (v.terms.clone(), v.constant, v.mu, v.by.clone())).collect::<Vec<_>>(), [(vec![(1, 1)], -3, 1, vec![(0, 1)])]);
    assert_eq!(p.proofs.iter().map(|q| (q.what, q.mu, q.terms.clone())).collect::<Vec<_>>(), [(What::Kept(0), 1, vec![(2, 1)]), (What::Lower, 1, vec![(HELD, 1)])]);
    let ok = check(p.clone()).unwrap();
    let package = pack::encode(&p).unwrap();
    assert_eq!(pack::decode(&package).unwrap().proofs, p.proofs);

    let refused = |p: &Program, what: &str, edit: &dyn Fn(&mut Program), why: &str| {
        let mut q = p.clone();
        edit(&mut q);
        let refusal = check(q).expect_err(what);
        assert!(refusal.layer == Layer::Bounds && refusal.msg.contains(why), "{what}: {refusal}");
    };
    // 没有那条理由，这一句就照“转一圈最多加 1”算。
    refused(&p, "拿掉", &|q| _ = q.proofs.remove(0), "转一圈以后不一定还成立");
    refused(&p, "说成是上界", &|q| q.proofs[0].what = What::Upper, "转一圈以后不一定还成立");
    refused(&p, "不凭任何关系", &|q| q.proofs[0].terms.clear(), "过了这一句赋值不一定还成立");
    refused(&p, "凭一条作废了的关系", &|q| q.proofs[0].terms[0].0 = 0, "还不知道的关系");
    refused(&p, "乘数是 0", &|q| q.proofs[0].mu = 0, "乘数是 0");
    refused(&p, "说的不变式不在表里", &|q| q.proofs[0].what = What::Kept(1), "不在表里");
    refused(&p, "挪到前一个表达式上", &|q| q.proofs[0].node -= 1, "");
    refused(&p, "挪到后一个表达式上", &|q| q.proofs[0].node += 1, "");
    // 不变式说得紧了（seen <= 2）：过不了赋值。说得松了（seen <= 4）：出了循环不够用。
    refused(&p, "说得紧了", &|q| q.invariants[0].constant = -2, "过了这一句赋值不一定还成立");
    refused(&p, "说得松了", &|q| q.invariants[0].constant = -4, "");
    // 老版本的包里写不了这种理由。
    for version in 0..7 {
        let mut old = package.clone();
        old[4] = version;
        assert!(admit(&old).is_err(), "{version}");
    }

    // 前面先减一次：减的那一句凭的是不变式自己，加的那一句凭的还是条件。
    let p = reading(&format!("let mut seen = 0; for line in text.lines() {{ if line == \"x\" {{ seen -= 1; }} {COUNT}"));
    assert_eq!(p.proofs.iter().map(|q| (q.what, q.mu, q.terms.clone())).collect::<Vec<_>>(), [(What::Kept(0), 1, vec![(HELD, 1)]), (What::Kept(0), 1, vec![(2, 1)]), (What::Lower, 1, vec![(HELD, 1)])]);
    let ok_too = check(p.clone()).unwrap();
    assert!(ok_too.steps() > ok.steps());
    // 加的那一句光凭不变式自己说不成（加了 1）。
    refused(&p, "加的那一句也凭不变式自己", &|q| q.proofs[1].terms = vec![(HELD, 1)], "过了这一句赋值不一定还成立");
    // 再带一条 2 × seen <= 6：进循环凭第 0 条（乘 2），减的那一句凭它自己，加的那一句凭条件（乘 2）。
    // 每一件都核对得过，可没有别的理由用到它。
    let (down, up) = (p.proofs[0].node, p.proofs[1].node);
    let more = |q: &mut Program| {
        q.invariants.push(Invariant { terms: vec![(1, 2)], constant: -6, mu: 1, by: vec![(0, 2)], ..q.invariants[0].clone() });
        q.proofs.insert(1, Proof { node: down, what: What::Kept(1), mu: 1, terms: vec![(HELD | 1, 1)] });
        q.proofs.insert(3, Proof { node: up, what: What::Kept(1), mu: 1, terms: vec![(2, 2)] });
    };
    refused(&p, "多带一条只靠自己的", &more, "第 1 条不变式没有用上");
    // 除数那里两条都用上（3 × (seen - 4) 减去两条，剩 -3）：放行，一步不差。只用新的那一条，原来那条就成了多余的。
    let mut both = p.clone();
    more(&mut both);
    (both.proofs[4].mu, both.proofs[4].terms) = (3, vec![(HELD, 1), (HELD | 1, 1)]);
    assert_eq!(check(both.clone()).unwrap().steps(), ok_too.steps());
    refused(&both, "只用新的那一条", &|q| (q.proofs[4].mu, q.proofs[4].terms) = (2, vec![(HELD | 1, 1)]), "第 0 条不变式没有用上");
}

/// 不变式过分岔：每一支末尾都得算数。少一支的理由，出了 `if` 它就不算数，后面凭它的理由不认。
#[test]
fn an_invariant_crosses_a_branch_only_if_every_arm_keeps_it() {
    const USE: &str = "if 100 / (4 - seen) > 30 { return Finding::hit(\"多\"); }";
    // 变量依次是 text、seen、line。加的那一支凭条件（第 2 条关系），减的那一支凭不变式自己，除数凭不变式。
    let p = reading(&format!("let mut seen = 0; for line in text.lines() {{ if line == \"x\" {{ if seen < 3 {{ seen += 1; }} }} else {{ seen -= 1; }} {USE} }}"));
    assert_eq!(p.proofs.iter().map(|q| (q.what, q.mu, q.terms.clone())).collect::<Vec<_>>(), [(What::Kept(0), 1, vec![(2, 1)]), (What::Kept(0), 1, vec![(HELD, 1)]), (What::Lower, 1, vec![(HELD, 1)])]);
    check(p.clone()).unwrap();
    let refused = |p: &Program, what: &str, edit: &dyn Fn(&mut Program), why: &str| {
        let mut q = p.clone();
        edit(&mut q);
        let refusal = check(q).expect_err(what);
        assert!(refusal.layer == Layer::Bounds && refusal.msg.contains(why), "{what}: {refusal}");
    };
    // 拿掉减的那一支的理由：转一圈还是守得住（只减不加），可那一支末尾它不算数，出了 if 也就不算数。
    refused(&p, "减的那一支不带理由", &|q| _ = q.proofs.remove(1), "还不知道的关系");
    refused(&p, "加的那一支不带理由", &|q| _ = q.proofs.remove(0), "还不知道的关系");


    // 前端不会给的理由，几丁也得拒。不变式是 count <= i。`count = i - 0` 带着“过了它还成立”的理由，前端放行；
    // 拿它的理由安到写成 `count = i + 1` 的程序上：两个程序只差一个符号、一个数字，表达式的编号一个不差。
    let forged = |inside: &str| {
        let text = |by: &str| {
            let inside = inside.replace("SET", &format!("count = i {by};"));
            format!("let Some(n) = text.trim().parse_int() else {{ return Finding::skipped(\"不是数字\"); }}; if n < 0 || n > 100 {{ return Finding::skipped(\"不合适\"); }} let mut count = 0; for i in 0..n {{ {inside} if 100 / (i - count + 1) > 5 {{ return Finding::hit(\"多\"); }} }}")
        };
        let good = reading(&text("- 0"));
        let kept: Vec<usize> = (0..good.proofs.len()).filter(|at| matches!(good.proofs[*at].what, What::Kept(_))).collect();
        assert!(!kept.is_empty(), "{inside}");
        let source = format!("check t() -> Finding reads \"/etc/x\" budget steps 100_000, bytes 1K total {{ let Ok(text) = fs::read(\"/etc/x\", max: 1K) else {{ return Finding::skipped(\"读不了\"); }}; {} Finding::pass() }}", text("+ 1"));
        assert!(wye_bounds::check_source(&source, None).is_err(), "{inside}");
        let mut bad = wye_types::check_source(&source).unwrap();
        (bad.moving, bad.invariants, bad.proofs) = (true, good.invariants.clone(), good.proofs.clone());
        // 原样安上去：那一句过不了。
        let refusal = check(bad.clone()).expect_err(inside);
        assert!(refusal.msg.contains("过了这一句赋值不一定还成立"), "{inside}: {refusal}");
        // 去掉那一句的理由（第一条）：后面凭不变式的那一条不认。
        bad.proofs.remove(kept[0]);
        let refusal = check(bad).expect_err(inside);
        assert!(refusal.layer == Layer::Bounds && refusal.msg.contains("还不知道的关系"), "{inside}: {refusal}");
    };
    // 一支里弄坏了：出了 if 不算数。
    forged("if i > 3 { SET }");
    forged("if i > 3 { if i > 4 { SET } } else if i > 2 { }");
    // 先弄坏了，后面只有一支把它重新说成立：另一支末尾不算数，出了 if 也不算数。
    forged("SET if i > 3 { count = i; }");
    forged("SET if i > 3 { count = i; } else if i > 2 { count = 0; } else if i > 1 { }");
    // `&&` 的右边、match 的一支。
    forged("if i > 3 && { SET true } { }");
    forged("match text.strip_prefix(\"a\") { Some(_) => { SET } None => {} }");
    forged("SET match text.strip_prefix(\"a\") { Some(_) => { count = i; } None => {} }");
}

/// 数组：类型、造数组、取下标、收成数组、说下标的理由、占的内存，改动任何一处都拒。
#[test]
fn damaging_an_array_is_refused() {
    let text = "check t() -> Finding budget steps 76, bytes 160 total { let Some(parts) = \"a:b:c\".split(\":\").collect(max: 4) else { return Finding::skipped(\"太多\"); }; for i in 0..parts.len() { if parts[i].is_empty() { return Finding::hit(\"有\"); } } let ports = [22, 2222]; if ports[1] > parts.len() { } Finding::pass() }";
    let p = wye_bounds::check_source(text, None).unwrap().0;
    // 预算是对着价目表手算的，一点不宽（算法见 wye-bounds/tests/rules.rs 里数组那几条）：
    //   let … else 16 步、两次切 69 + 68 粒；for 的头 4 步、最多 4 圈、每圈 10 步；let ports 5 步；if 7 步；结论 1 步。
    //   内存：parts 这个变量 4 × 16，collect 那个式子 4 × 16；ports 这个变量 2 × 8，写出来的数组 2 × 8。
    let ok = check(p.clone()).unwrap();
    assert_eq!((ok.steps(), ok.bytes()), (76, 160));
    // `parts[i]` 靠一条理由（i 比长度小）；`ports[1]` 看范围就够。
    assert_eq!(p.proofs.iter().map(|q| q.what).collect::<Vec<_>>(), [What::Index]);
    // 用了数组的是版本 4 的包；标成前面的版本读不通。
    let package = pack::encode(&p).unwrap();
    assert!(package.starts_with(b"WYE\0\x04"));
    assert_eq!(admit(&package).unwrap().steps(), 76);
    for version in 0..4 {
        let mut old = package.clone();
        old[4] = version;
        assert!(admit(&old).is_err(), "{version}");
    }

    let refused = |what: &str, layer: Layer, why: &str, edit: &dyn Fn(&mut Program)| {
        let mut q = p.clone();
        edit(&mut q);
        let refusal = check(q).expect_err(what);
        assert!(refusal.layer == layer && refusal.msg.contains(why), "{what}: {refusal}");
    };
    // 理由。
    refused("拿掉理由", Layer::Bounds, "下标可能超出数组的长度", &|q| q.proofs.clear());
    refused("理由不用任何关系", Layer::Bounds, "", &|q| q.proofs[0].terms.clear());
    refused("说成是上界", Layer::Bounds, "", &|q| q.proofs[0].what = What::Upper);
    refused("挪到后一个表达式上", Layer::Bounds, "", &|q| q.proofs[0].node += 1);
    refused("挪到前一个表达式上", Layer::Bounds, "", &|q| q.proofs[0].node -= 1);
    refused("式子的乘数是 0", Layer::Bounds, "乘数是 0", &|q| q.proofs[0].mu = 0);
    // 内存。
    refused("内存少一个字节", Layer::Bounds, "", &|q| q.contract.bytes.as_mut().unwrap().value = 159);
    refused("不写内存预算", Layer::Bounds, "", &|q| q.contract.bytes = None);
    // 变量。
    let local = |name: &str| p.locals.iter().position(|l| l.name == name).unwrap();
    let (parts, ports, i) = (local("parts"), local("ports"), local("i"));
    refused("数组放进可变的变量", Layer::Types, "", &|q| q.locals[ports].mutable = true);
    refused("收来的数组放进可变的变量", Layer::Types, "", &|q| q.locals[parts].mutable = true);
    for other in [Ty::array(Ty::Int, 3), Ty::array(Ty::Int, 1), Ty::array(Ty::Int, 0), Ty::array(Ty::Int, 257), Ty::array(Ty::Str, 2), Ty::array(Ty::array(Ty::Int, 2), 2), Ty::array(Ty::seq(Ty::Str), 2)] {
        refused("变量的类型换一个数组", Layer::Types, "", &|q| q.locals[ports].ty = other.clone());
    }

    // 程序里的每一处：下标、造数组、收成数组。
    let each = |what: &str, layer: Layer, why: &str, change: &dyn Fn(&mut Expr) -> bool| {
        let all = each_change(&p, &|part| match part {
            Part::Expr(e) => change(e),
            _ => false,
        });
        assert!(!all.is_empty(), "{what}");
        for q in all {
            let refusal = check(q).expect_err(what);
            assert!(refusal.layer == layer && refusal.msg.contains(why), "{what}: {refusal}");
        }
    };
    let (parts, ports, i) = (parts as u32, ports as u32, i as u32);
    let set = |e: &mut Expr, n: i64| match &mut e.kind {
        ExprKind::Index(id, index) if *id == ports => {
            index.kind = ExprKind::Int(n);
            true
        }
        _ => false,
    };
    each("下标多一", Layer::Bounds, "下标可能超出数组的长度", &|e| set(e, 2));
    each("下标是负数", Layer::Bounds, "下标可能是负数", &|e| set(e, -1));
    each("取另一个数组的下标", Layer::Types, "", &|e| match &mut e.kind {
        ExprKind::Index(id, _) => {
            *id = if *id == ports { parts } else { ports };
            true
        }
        _ => false,
    });
    for other in [i, u32::MAX] {
        each("取不是数组的东西的下标", Layer::Types, "", &|e| match &mut e.kind {
            ExprKind::Index(id, _) => {
                *id = other;
                true
            }
            _ => false,
        });
    }
    each("下标不是数", Layer::Types, "", &|e| match &mut e.kind {
        ExprKind::Index(_, index) => {
            **index = Expr { ty: Ty::Bool, kind: ExprKind::Bool(true), at: index.at };
            true
        }
        _ => false,
    });
    for max in [5, 3, 0, 257] {
        each("收的个数和类型对不上", Layer::Types, "", &|e| match &mut e.kind {
            ExprKind::Call(Func::SeqCollect, args) => {
                args[1].kind = ExprKind::Int(max);
                true
            }
            _ => false,
        });
    }
    each("数组多一个成员", Layer::Types, "", &|e| match &mut e.kind {
        ExprKind::Array(items) => {
            items.push(items[0].clone());
            true
        }
        _ => false,
    });
    each("数组一个成员都没有", Layer::Types, "", &|e| match &mut e.kind {
        ExprKind::Array(items) => {
            items.clear();
            true
        }
        _ => false,
    });
    each("数组里混进别的类型", Layer::Types, "", &|e| match &mut e.kind {
        ExprKind::Array(items) => {
            items[0] = Expr { ty: Ty::Str, kind: ExprKind::Str("x".into()), at: items[0].at };
            true
        }
        _ => false,
    });
    // 下标换成 0 是另一个守规矩的程序：照样放行，一步不差。
    let zero = each_change(&p, &|part| match part {
        Part::Expr(e) => set(e, 0),
        _ => false,
    });
    assert_eq!(zero.len(), 1);
    assert_eq!(check(zero.into_iter().next().unwrap()).unwrap().steps(), 76);

    // 数组里套数组：各处的类型都对得上，也拒——成员只能是数据。
    let mut q = wye_bounds::check_source("check t() -> Finding budget steps 100, bytes 100 total { let a = [1]; if a.len() > 0 { } Finding::pass() }", None).unwrap().0;
    check(q.clone()).unwrap();
    let two = Ty::array(Ty::array(Ty::Int, 1), 1);
    q.locals[0].ty = two.clone();
    let Stmt::Let { init, .. } = &mut q.body.stmts[0] else { panic!() };
    let inner = init.clone();
    *init = Expr { ty: two.clone(), at: inner.at, kind: ExprKind::Array(vec![inner]) };
    let Stmt::Expr(Expr { kind: ExprKind::If(cond, ..), .. }) = &mut q.body.stmts[1] else { panic!() };
    let ExprKind::Binary(_, len, _) = &mut cond.kind else { panic!() };
    let ExprKind::Call(Func::ArrayLen, args) = &mut len.kind else { panic!() };
    args[0].ty = two;
    assert_eq!(check(q).expect_err("数组套数组").layer, Layer::Types);

    // 数组进不了函数：参数换成数组，函数体和调用的地方都跟着改好，也拒。
    let mut q = wye_bounds::check_source("fn big(n: Int) -> Bool { n > 0 } check t() -> Finding budget steps 100, bytes 100 total { if big(1) { } Finding::pass() }", None).unwrap().0;
    check(q.clone()).unwrap();
    let one = Ty::array(Ty::Int, 1);
    let n = q.locals.iter().position(|l| l.name == "n").unwrap();
    q.locals[n].ty = one.clone();
    let Some(tail) = &mut q.funcs[0].body.tail else { panic!() };
    let ExprKind::Binary(_, left, _) = &mut tail.kind else { panic!() };
    let read = (**left).clone();
    **left = Expr { ty: Ty::Int, at: read.at, kind: ExprKind::Call(Func::ArrayLen, vec![Expr { ty: one.clone(), ..read }]) };
    let Stmt::Expr(Expr { kind: ExprKind::If(cond, ..), .. }) = &mut q.body.stmts[0] else { panic!() };
    let ExprKind::Invoke(_, args) = &mut cond.kind else { panic!() };
    let given = args[0].clone();
    args[0] = Expr { ty: one, at: given.at, kind: ExprKind::Array(vec![given]) };
    assert_eq!(check(q).expect_err("参数是数组").layer, Layer::Types);
}

/// 把缓冲区借给函数（S26）：借的是哪一个、借给谁、函数头上怎么写、调用回来还知道什么，改动任何一处都拒。
#[test]
fn damaging_a_lent_buffer_is_refused() {
    let text = "fn add(xs: &mut [Int; max 4], ys: &mut [Int; max 4], n: Int) -> Bool { if xs.len() >= 4 || ys.len() >= 4 { return false; } xs.push(n); ys.push(n); true }
        probe t(line: Str max 64) -> Int budget steps 39, bytes 80 total { let mut a: [Int; max 4] = []; let mut b: [Int; max 4] = []; let mut c: [Int; max 2] = []; c.push(line.len()); if add(&mut a, &mut b, 7) { a.len() } else { c[0] } }";
    let mut p = wye_types::check_source(text).unwrap();
    wye_bounds::prove(&mut p).unwrap();
    // 预算手算：声明 3 × 3；push(line.len()) 3；if 1、调用 1、两个 &mut 2、7 是 1；
    // 函数体：语句 1、if 1、|| 1、两次比较各 4、return 那一支 3，14 步；两次 push 各 2；true 1，一共 19；最后贵的那一支 3（块 1、取成员 2；和问长度一样）。
    // 内存：a 4 × 8、b 4 × 8、c 2 × 8；函数借的不另算。
    let ok = check(p.clone()).unwrap_or_else(|e| panic!("{e}，前端算的是 {:?}", wye_bounds::measure(&p)));
    assert_eq!(wye_bounds::measure(&p).unwrap(), wye_bounds::Measured { steps: ok.steps(), bytes: ok.bytes() });
    assert_eq!((ok.steps(), ok.bytes()), (9 + 3 + 5 + 19 + 3, 80));
    assert!(p.uses_buffers() && pack::encode(&p).is_none());
    // 函数头上每个参数的要求：两个是借的，一个没有。
    assert_eq!(p.funcs[0].contract.as_ref().unwrap().needs, vec![Need::Buffer, Need::Buffer, Need::Any]);

    let refused = |what: &str, layer: Layer, why: &str, edit: &dyn Fn(&mut Program)| {
        let mut q = p.clone();
        edit(&mut q);
        let refusal = check(q).expect_err(what);
        assert!(refusal.layer == layer && refusal.msg.contains(why), "{what}: {refusal}");
    };
    fn args(q: &mut Program) -> &mut Vec<Expr> {
        let tail = q.body.tail.as_mut().unwrap();
        let ExprKind::If(cond, ..) = &mut tail.kind else { panic!() };
        let ExprKind::Invoke(_, args) = &mut cond.kind else { panic!() };
        args
    }
    let local = |name: &str| p.locals.iter().position(|l| l.name == name).unwrap() as u32;
    let (a, c, line) = (local("a"), local("c"), local("line"));

    // 调用的那一侧。
    refused("同一个借两次", Layer::Types, "在一次调用里借了两回", &|q| args(q)[1].kind = ExprKind::Lend(a));
    refused("借的是短一点的那个", Layer::Types, "借出去的缓冲区要的是", &|q| args(q)[0].kind = ExprKind::Lend(c));
    refused("短一点的，类型也跟着改", Layer::Types, "借出去的缓冲区要的是", &|q| args(q)[0] = Expr { ty: Ty::array(Ty::Int, 2), at: Default::default(), kind: ExprKind::Lend(c) });
    refused("借的不是缓冲区", Layer::Types, "借用在了不是缓冲区的变量", &|q| args(q)[0].kind = ExprKind::Lend(line));
    refused("借的是没有的变量", Layer::Types, "这里用不了变量", &|q| args(q)[0].kind = ExprKind::Lend(999));
    refused("借的是函数里的那个参数", Layer::Types, "这里用不了变量", &|q| args(q)[0].kind = ExprKind::Lend(q.starts().unwrap()[0]));
    refused("不是借，是整个拿来", Layer::Types, "要借一个缓冲区", &|q| args(q)[0].kind = ExprKind::Local(a));
    refused("给的是一个新的空数组", Layer::Types, "要借一个缓冲区", &|q| args(q)[0].kind = ExprKind::Array(Vec::new()));
    refused("借给收整数的参数", Layer::Types, "只能借给一次函数调用", &|q| args(q)[2] = Expr { ty: Ty::array(Ty::Int, 4), at: Default::default(), kind: ExprKind::Lend(a) });
    refused("少给一个", Layer::Types, "参数个数不对", &|q| _ = args(q).remove(0));
    // 借只能写在调用的参数里：别的地方一律不收。
    let lend = |id: u32| Expr { ty: Ty::array(Ty::Int, 4), at: Default::default(), kind: ExprKind::Lend(id) };
    refused("单独一句", Layer::Types, "只能借给一次函数调用", &|q| q.body.stmts.push(Stmt::Expr(lend(a))));
    refused("放进变量", Layer::Types, "一开始不是空的", &|q| {
        let Stmt::Let { init, .. } = &mut q.body.stmts[0] else { panic!() };
        *init = lend(a);
    });
    refused("交给问长度的那个方法", Layer::Types, "只能借给一次函数调用", &|q| {
        let tail = q.body.tail.as_mut().unwrap();
        let ExprKind::If(_, then, _) = &mut tail.kind else { panic!() };
        let ExprKind::Call(Func::ArrayLen, of) = &mut then.tail.as_mut().unwrap().kind else { panic!() };
        of[0] = lend(a);
    });
    refused("还没有声明就借", Layer::Types, "这里用不了变量", &|q| {
        let first = q.body.stmts.remove(0);
        q.body.stmts.push(first);
        // `a` 的声明挪到了最后；借的那一处换到前面去。
        let call = { let tail = q.body.tail.as_ref().unwrap(); let ExprKind::If(cond, ..) = &tail.kind else { panic!() }; (**cond).clone() };
        q.body.stmts.insert(1, Stmt::Expr(call));
    });

    // 函数头。
    let need = |q: &mut Program, at: usize, need: Need| q.funcs[0].contract.as_mut().unwrap().needs[at] = need;
    refused("没有说这个参数是借的", Layer::Types, "的要求不成样子", &|q| need(q, 0, Need::Any));
    refused("说整数那个是借的", Layer::Types, "的要求不成样子", &|q| need(q, 2, Need::Buffer));
    refused("拿掉契约", Layer::Types, "收一个缓冲区，却没有契约", &|q| q.funcs[0].contract = None);
    let first = p.starts().unwrap()[0] as usize;
    refused("参数不可变", Layer::Types, "不是数据", &|q| q.locals[first].mutable = false);
    refused("参数换成短一点的", Layer::Types, "缓冲区上写的类型不对", &|q| q.locals[first].ty = Ty::array(Ty::Int, 2));
    refused("参数换成长一点的", Layer::Types, "缓冲区上写的类型不对", &|q| q.locals[first].ty = Ty::array(Ty::Int, 5));
    refused("函数里又声明一次", Layer::Types, "声明了两次", &|q| {
        let id = q.starts().unwrap()[0];
        let at = Default::default();
        let ty = Ty::array(Ty::Int, 4);
        let empty = Expr { ty, at, kind: ExprKind::Array(Vec::new()) };
        q.funcs[0].body.stmts.insert(0, Stmt::Let { pat: Pat::Bind(id), init: empty, else_: None });
    });

    // 预算：少一步、少一个字节都不行；函数里说“还没满”的理由一条也不能少。
    refused("少一步", Layer::Bounds, "最坏要 39 步", &|q| q.contract.steps.as_mut().unwrap().value -= 1);
    refused("少一个字节", Layer::Bounds, "最多要占 80 字节", &|q| q.contract.bytes.as_mut().unwrap().value -= 1);
    for k in 0..p.proofs.len() {
        refused("少一条理由", Layer::Bounds, "", &|q| _ = q.proofs.remove(k));
    }

    // 调用回来以后还拿以前知道的“没满”当真：把一个守规矩的程序里问长度的那一句拿掉。
    let text = "fn add(xs: &mut [Int; max 4]) -> Bool { if xs.len() >= 4 { return false; } xs.push(7); true }
        probe t(line: Str max 64) -> Int budget steps 1, bytes 1 total { let mut a: [Int; max 4] = []; a.push(line.len()); let _ = add(&mut a); if a.len() < 4 { a.push(1); } a[0] }";
    let mut q = wye_types::check_source(text).unwrap();
    wye_bounds::prove(&mut q).unwrap();
    let worst = wye_bounds::measure(&q).unwrap();
    q.contract.steps = Some(Limit { value: worst.steps, at: Default::default() });
    q.contract.bytes = Some(Limit { value: worst.bytes, at: Default::default() });
    check(q.clone()).unwrap();
    // 把 `add` 挪到问长度的后面：问的时候没满，加的时候不一定。
    let mut late = q.clone();
    let call = late.body.stmts.remove(2);
    let Stmt::Expr(Expr { kind: ExprKind::If(_, then, _), .. }) = &mut late.body.stmts[2] else { panic!() };
    then.stmts.insert(0, call);
    let refusal = check(late).expect_err("问完了又借出去");
    assert!(refusal.layer == Layer::Bounds, "{refusal}");
}

/// 往外面给的缓冲区里写（S26）：几个、是哪几个变量、成员是什么、放进去的数在不在 0 到 255 里，改动任何一处都拒。
#[test]
fn damaging_what_a_probe_hands_out_is_refused() {
    let text = "probe t(line: Str max 64, out: &mut [Byte; max 4], at: &mut [Int; max 2]) -> Int budget steps 14, bytes 20 total { out.push(7); let b = out[0]; at.push(b); at.push(line.len()); b }";
    let p = wye_bounds::check_source(text, None).unwrap().0;
    // 对着价目表手算的：out.push(7) 2 步；let b = out[0] 是语句 1、取 1、下标 1、模式 1；at.push(b) 2 步；at.push(line.len()) 3 步；
    // 最后的 b 1 步。进来就有的缓冲区不用声明，不算步数。内存照放满记：4 × 1 + 2 × 8。
    let ok = check(p.clone()).unwrap();
    assert_eq!((ok.steps(), ok.bytes()), (12, 20));
    assert_eq!((p.outs, p.out_ids().collect::<Vec<_>>(), p.params.len()), (2, vec![1, 2], 1));
    assert!(p.uses_buffers() && pack::encode(&p).is_none());
    let refused = |what: &str, layer: Layer, why: &str, edit: &dyn Fn(&mut Program)| {
        let mut q = p.clone();
        edit(&mut q);
        let refusal = check(q).expect_err(what);
        assert!(refusal.layer == layer && refusal.msg.contains(why), "{what}: {refusal}");
    };
    refused("少说一个：它就成了没有声明的变量", Layer::Types, "这里用不了变量", &|q| q.outs = 1);
    refused("一个也不说", Layer::Types, "这里用不了变量", &|q| q.outs = 0);
    refused("多说一个：后面那个变量不是缓冲区", Layer::Types, "", &|q| q.outs = 3);
    for outs in [5, 100, u32::MAX] {
        refused("说得太多", Layer::Types, "不成样子", &|q| q.outs = outs);
    }
    refused("一段文字也不收", Layer::Types, "", &|q| q.params.clear());
    refused("把文字算成缓冲区", Layer::Types, "", &|q| {
        q.params.clear();
        q.outs = 3;
    });
    for ty in [Ty::Byte, Ty::Int, Ty::Str, Ty::array(Ty::Byte, 0), Ty::array(Ty::Byte, 1_048_577), Ty::array(Ty::Str, 4), Ty::array(Ty::Bool, 4), Ty::array(Ty::array(Ty::Byte, 2), 4), Ty::array(Ty::option(Ty::Byte), 4), Ty::array(Ty::Finding, 4)] {
        refused("缓冲区换一种类型", Layer::Types, "", &|q| q.locals[1].ty = ty.clone());
    }
    refused("缓冲区放在不可变的变量里", Layer::Types, "", &|q| q.locals[1].mutable = false);
    refused("最多只放得下一个", Layer::Bounds, "看不出它还没满", &|q| q.locals[2].ty = Ty::array(Ty::Int, 1));
    refused("内存少一个字节", Layer::Bounds, "", &|q| q.contract.bytes.as_mut().unwrap().value = 19);
    refused("步数少一步", Layer::Bounds, "", &|q| q.contract.steps.as_mut().unwrap().value = 11);
    // 放进字节缓冲区的数：两头各一个正好的，出去一步就拒。
    let put = |q: &mut Program, n: i64| {
        let Stmt::Push { value, .. } = &mut q.body.stmts[0] else { panic!("头一句是往里加") };
        value.kind = ExprKind::Int(n);
    };
    for n in [0, 255] {
        let mut q = p.clone();
        put(&mut q, n);
        check(q).unwrap_or_else(|e| panic!("{n}: {e}"));
    }
    for n in [-1, 256, i64::MIN, i64::MAX] {
        refused("放进去的不是一个字节", Layer::Bounds, "0 到 255", &|q| put(q, n));
    }
    // 成员是整数的换成是字节的：长度最多 64，还放得下；换过来的那一个，改成 300 就放不下。
    let mut q = p.clone();
    q.locals[2].ty = Ty::array(Ty::Byte, 2);
    q.contract.bytes.as_mut().unwrap().value = 6;
    check(q.clone()).unwrap();
    q.params[0] = 300;
    assert!(check(q).expect_err("长度可能到 300").msg.contains("0 到 255"));
    // Byte 当不了变量、参数、结果的类型。
    let b = p.locals.iter().position(|l| l.name == "b").unwrap();
    refused("变量是 Byte", Layer::Types, "", &|q| q.locals[b].ty = Ty::Byte);
    refused("结果是 Byte", Layer::Types, "", &|q| q.ret = Ty::Byte);
    // 检查和修复里没有这一种。
    let mut check_with = wye_types::check_source("check t() -> Finding budget steps 9 total { Finding::pass() }").unwrap();
    check_with.outs = 1;
    assert_eq!(check(check_with).expect_err("检查没有地方往外写").layer, Layer::Types);
}

/// 缓冲区（S24）：声明、往里加、改成员、取成员、说“还没满”“下标在里面”的理由、占的内存，改动任何一处都拒。
/// 它只有探针里能有，装不进程序包。
#[test]
fn damaging_a_buffer_is_refused() {
    let text = "probe t(line: Str max 64) -> Int budget steps 20, bytes 32 total { let mut xs: [Int; max 4] = []; xs.push(line.len()); xs.push(7); xs[1] = xs[0]; if xs[1] > xs.len() { 1 } else { 2 } }";
    let p = wye_bounds::check_source(text, None).unwrap().0;
    // 预算是对着价目表手算的，一点不宽（算法见 wye-bounds/tests/rules.rs 里缓冲区那一条）：
    //   声明 3 步；push(line.len()) 3 步；push(7) 2 步；xs[1] = xs[0] 4 步；最后的 if 6 步加贵的那一支 2 步。内存：4 × 8。
    let ok = check(p.clone()).unwrap();
    assert_eq!((ok.steps(), ok.bytes()), (20, 32));
    // 两次加各一条理由，两次取各一条，改的那一次一条。
    let count = |what: What| p.proofs.iter().filter(|q| q.what == what).count();
    assert_eq!((count(What::Room), count(What::Index), count(What::Place), p.proofs.len()), (2, 2, 1, 5));
    assert!(p.uses_buffers() && p.moving && pack::encode(&p).is_none());

    let refused = |what: &str, layer: Layer, why: &str, edit: &dyn Fn(&mut Program)| {
        let mut q = p.clone();
        edit(&mut q);
        let refusal = check(q).expect_err(what);
        assert!(refusal.layer == layer && refusal.msg.contains(why), "{what}: {refusal}");
    };
    // 理由：五条里拿掉哪一条都不行；换一种说法、挪地方、乘数是 0 也不行。
    let at = |what: What, nth: usize| p.proofs.iter().enumerate().filter(|(_, q)| q.what == what).nth(nth).unwrap().0;
    for nth in 0..2 {
        refused("拿掉“还没满”的理由", Layer::Bounds, "往缓冲区里加的时候，看不出它还没满", &|q| _ = q.proofs.remove(at(What::Room, nth)));
        refused("拿掉取成员的理由", Layer::Bounds, "下标可能超出缓冲区的长度", &|q| _ = q.proofs.remove(at(What::Index, nth)));
    }
    refused("拿掉改成员的理由", Layer::Bounds, "要改的下标可能超出缓冲区现在的长度", &|q| _ = q.proofs.remove(at(What::Place, 0)));
    refused("一条理由都不带", Layer::Bounds, "", &|q| q.proofs.clear());
    for k in 0..p.proofs.len() {
        refused("理由不用任何关系", Layer::Bounds, "", &|q| q.proofs[k].terms.clear());
        refused("式子的乘数是 0", Layer::Bounds, "乘数是 0", &|q| q.proofs[k].mu = 0);
        refused("挪到后一个表达式上", Layer::Bounds, "", &|q| q.proofs[k].node += 1);
        for other in [What::Room, What::Index, What::Place, What::Upper, What::Lower] {
            if other != p.proofs[k].what {
                refused("换一种说法", Layer::Bounds, "", &|q| q.proofs[k].what = other);
            }
        }
    }
    // 用了缓冲区的程序，关系里总是算着可变的变量：它的长度是一个会变的数。
    refused("不算可变的变量", Layer::Bounds, "用了缓冲区的程序，关系里要算上可变的变量", &|q| q.moving = false);
    // 内存。
    refused("内存少一个字节", Layer::Bounds, "", &|q| q.contract.bytes.as_mut().unwrap().value = 31);
    refused("不写内存预算", Layer::Bounds, "", &|q| q.contract.bytes = None);
    refused("步数少一步", Layer::Bounds, "", &|q| q.contract.steps.as_mut().unwrap().value = 19);

    // 变量。
    let local = |name: &str| p.locals.iter().position(|l| l.name == name).unwrap();
    let (line, xs) = (local("line") as u32, local("xs"));
    refused("缓冲区放进不可变的变量", Layer::Types, "", &|q| q.locals[xs].mutable = false);
    for other in [Ty::array(Ty::Int, 3), Ty::array(Ty::Int, 5), Ty::array(Ty::Int, 0), Ty::array(Ty::Int, 1_048_577), Ty::array(Ty::Str, 4), Ty::array(Ty::array(Ty::Int, 2), 4), Ty::array(Ty::Finding, 4), Ty::array(Ty::seq(Ty::Str), 4), Ty::Int] {
        refused("变量的类型换一个", Layer::Types, "", &|q| q.locals[xs].ty = other.clone());
    }
    // 声明的那一句跟着一起改：类型对得上了，别的地方对不上。
    let resize = |q: &mut Program, ty: Ty| {
        q.locals[xs].ty = ty.clone();
        let Stmt::Let { init, .. } = &mut q.body.stmts[0] else { panic!() };
        init.ty = ty.clone();
        // 问长度的那一处写着缓冲区的类型。
        let Some(tail) = &mut q.body.tail else { panic!() };
        let ExprKind::If(cond, ..) = &mut tail.kind else { panic!() };
        let ExprKind::Binary(_, _, len) = &mut cond.kind else { panic!() };
        let ExprKind::Call(Func::ArrayLen, args) = &mut len.kind else { panic!() };
        args[0].ty = ty;
    };
    refused("最多只放得下一个", Layer::Bounds, "往缓冲区里加的时候，看不出它还没满", &|q| resize(q, Ty::array(Ty::Int, 1)));
    refused("最多一个都放不下", Layer::Types, "不成样子", &|q| resize(q, Ty::array(Ty::Int, 0)));
    refused("比最多的还多一个", Layer::Types, "不成样子", &|q| resize(q, Ty::array(Ty::Int, 1_048_577)));
    refused("成员换成文字", Layer::Types, "", &|q| resize(q, Ty::array(Ty::Str, 4)));
    refused("成员是结论", Layer::Types, "", &|q| resize(q, Ty::array(Ty::Finding, 4)));
    refused("成员是数组", Layer::Types, "", &|q| resize(q, Ty::array(Ty::array(Ty::Int, 2), 4)));
    // 最多两个的、最多 1,048,576 个的是另一个守规矩的程序：两个正好放得下。步数一步不差；内存是照最多几个记的。
    for (max, bytes) in [(2u32, 16u64), (1_048_576, 8 * 1_048_576)] {
        let mut q = p.clone();
        resize(&mut q, Ty::array(Ty::Int, max));
        q.contract.bytes.as_mut().unwrap().value = bytes;
        let roomy = check(q.clone()).unwrap();
        assert_eq!((roomy.steps(), roomy.bytes()), (20, bytes), "{max}");
        q.contract.bytes.as_mut().unwrap().value = bytes - 1;
        assert_eq!(check(q).expect_err("内存少一个字节").layer, Layer::Bounds);
    }

    // 每一句。
    let stmt = |what: &str, layer: Layer, why: &str, edit: &dyn Fn(&mut Vec<Stmt>)| refused(what, layer, why, &|q| edit(&mut q.body.stmts));
    let (int, flag, word) = (|n: i64| Expr { ty: Ty::Int, at: Default::default(), kind: ExprKind::Int(n) }, Expr { ty: Ty::Bool, at: Default::default(), kind: ExprKind::Bool(true) }, Expr { ty: Ty::Str, at: Default::default(), kind: ExprKind::Str("x".into()) });
    let empty = Expr { ty: p.locals[xs].ty.clone(), at: Default::default(), kind: ExprKind::Array(Vec::new()) };
    let whole = Expr { ty: p.locals[xs].ty.clone(), at: Default::default(), kind: ExprKind::Local(xs as u32) };
    let xs = xs as u32;
    // 声明。
    stmt("没有声明", Layer::Types, "这里用不了变量", &|s| _ = s.remove(0));
    stmt("声明两次", Layer::Types, "声明了两次", &|s| s.insert(1, s[0].clone()));
    stmt("用过以后再声明一次", Layer::Types, "声明了两次", &|s| s.insert(2, s[0].clone()));
    stmt("先用后声明", Layer::Types, "这里用不了变量", &|s| s.swap(0, 1));
    stmt("一开始不是空的", Layer::Types, "一开始不是空的", &|s| {
        let Stmt::Let { init, .. } = &mut s[0] else { panic!() };
        init.kind = ExprKind::Array(vec![int(1)]);
    });
    stmt("一开始是别的值", Layer::Types, "一开始不是空的", &|s| {
        let Stmt::Let { init, .. } = &mut s[0] else { panic!() };
        init.kind = ExprKind::Int(0);
    });
    stmt("声明带着 else", Layer::Types, "", &|s| {
        let Stmt::Let { else_, .. } = &mut s[0] else { panic!() };
        *else_ = Some(Block { stmts: vec![Stmt::Expr(Expr { ty: Ty::Never, at: Default::default(), kind: ExprKind::Return(Box::new(int(0))) })], tail: None, ty: Ty::Never });
    });
    stmt("声明不接在变量里", Layer::Types, "", &|s| {
        let Stmt::Let { pat, .. } = &mut s[0] else { panic!() };
        *pat = Pat::Wild;
    });
    stmt("声明在一个块里，出了块还用", Layer::Types, "这里用不了变量", &|s| {
        let inner = Block { stmts: vec![s[0].clone()], tail: None, ty: Ty::Unit };
        s[0] = Stmt::Expr(Expr { ty: Ty::Unit, at: Default::default(), kind: ExprKind::Block(inner) });
    });
    // 往里加。
    stmt("多加一个", Layer::Bounds, "", &|s| s.insert(3, s[2].clone()));
    stmt("多加三个", Layer::Bounds, "", &|s| (0..3).for_each(|_| s.insert(3, s[2].clone())));
    stmt("少加一个", Layer::Bounds, "", &|s| _ = s.remove(2));
    stmt("加到不是缓冲区的变量里", Layer::Types, "push 用在了不是缓冲区的变量", &|s| {
        let Stmt::Push { local, .. } = &mut s[2] else { panic!() };
        *local = line;
    });
    stmt("加到没有的变量里", Layer::Types, "", &|s| {
        let Stmt::Push { local, .. } = &mut s[2] else { panic!() };
        *local = u32::MAX;
    });
    for wrong in [flag.clone(), word.clone(), empty.clone()] {
        stmt("加的不是成员的类型", Layer::Types, "", &|s| {
            let Stmt::Push { value, .. } = &mut s[2] else { panic!() };
            *value = wrong.clone();
        });
    }
    // 改成员。
    let put = |s: &mut Vec<Stmt>, f: &dyn Fn(&mut LocalId, &mut Expr, &mut Expr)| {
        let Stmt::Put { local, index, value } = &mut s[3] else { panic!() };
        f(local, index, value);
    };
    stmt("改的下标多一", Layer::Bounds, "要改的下标可能超出缓冲区现在的长度", &|s| put(s, &|_, index, _| *index = int(2)));
    stmt("改的下标比最多的还大", Layer::Bounds, "", &|s| put(s, &|_, index, _| *index = int(4)));
    stmt("改的下标是负数", Layer::Bounds, "下标可能是负数", &|s| put(s, &|_, index, _| *index = int(-1)));
    stmt("改的下标不是数", Layer::Types, "", &|s| put(s, &|_, index, _| *index = flag.clone()));
    stmt("改成别的类型", Layer::Types, "", &|s| put(s, &|_, _, value| *value = word.clone()));
    stmt("改的不是缓冲区", Layer::Types, "改成员用在了不是缓冲区的变量", &|s| put(s, &|local, _, _| *local = line));
    // 下标换成 0 是另一个守规矩的程序：照样放行，一步不差。
    let mut q = p.clone();
    put(&mut q.body.stmts, &|_, index, _| *index = int(0));
    assert_eq!(check(q).unwrap().steps(), 20);
    // 整个拿来用：赋值、当一个值、拿来走一遍。
    let four = Expr { kind: ExprKind::Array(vec![int(1), int(2), int(3), int(4)]), ..empty.clone() };
    stmt("整个换掉", Layer::Types, "不能整个换掉", &|s| s.insert(3, Stmt::Assign { local: xs, value: four.clone() }));
    stmt("整个换成空的", Layer::Types, "", &|s| s.insert(3, Stmt::Assign { local: xs, value: empty.clone() }));
    stmt("整个当值用", Layer::Types, "不能整个拿来用", &|s| s.insert(3, Stmt::Let { pat: Pat::Wild, init: whole.clone(), else_: None }));
    stmt("整个加进它自己里面", Layer::Types, "", &|s| s.insert(3, Stmt::Push { local: xs, value: whole.clone() }));
    stmt("拿来走一遍", Layer::Types, "不能整个拿来用", &|s| {
        let body = Block { stmts: Vec::new(), tail: None, ty: Ty::Unit };
        s.insert(3, Stmt::For { pat: Pat::Wild, iter: Iter::Each(whole.clone()), body, at: Default::default() });
    });

    // 程序里的每一处取成员。
    let each = |what: &str, layer: Layer, why: &str, change: &dyn Fn(&mut Expr) -> bool| {
        let all = each_change(&p, &|part| match part {
            Part::Expr(e) => change(e),
            _ => false,
        });
        assert!(!all.is_empty(), "{what}");
        for q in all {
            let refusal = check(q).expect_err(what);
            assert!(refusal.layer == layer && refusal.msg.contains(why), "{what}: {refusal}");
        }
    };
    let set = |e: &mut Expr, n: i64| match &mut e.kind {
        ExprKind::Index(_, index) => {
            index.kind = ExprKind::Int(n);
            true
        }
        _ => false,
    };
    each("取的下标多一", Layer::Bounds, "下标可能超出缓冲区的长度", &|e| set(e, 2));
    each("取的下标比最多的还大", Layer::Bounds, "", &|e| set(e, 4));
    each("取的下标是负数", Layer::Bounds, "下标可能是负数", &|e| set(e, -1));
    each("取不是缓冲区的东西", Layer::Bounds, "", &|e| match &mut e.kind {
        // 变量 0 是那段文字：按字节取是另一回事，要的是另一条理由。
        ExprKind::Index(id, _) => {
            *id = line;
            true
        }
        _ => false,
    });
    each("问长度的地方写的类型不对", Layer::Types, "", &|e| match &mut e.kind {
        ExprKind::Call(Func::ArrayLen, args) => {
            args[0].ty = Ty::array(Ty::Int, 3);
            true
        }
        _ => false,
    });

    // 检查里不能有：一项用了数组的检查，把那个数组改成缓冲区的样子。
    let mut q = wye_bounds::check_source("check t() -> Finding budget steps 100, bytes 100 total { let a = [1]; if a.len() > 0 { } Finding::pass() }", None).unwrap().0;
    check(q.clone()).unwrap();
    q.locals[0].mutable = true;
    let Stmt::Let { init, .. } = &mut q.body.stmts[0] else { panic!() };
    init.kind = ExprKind::Array(Vec::new());
    q.body.stmts.insert(1, Stmt::Push { local: 0, value: int(1) });
    q.moving = true;
    let refusal = check(q.clone()).expect_err("检查里的缓冲区");
    assert!(refusal.layer == Layer::Types && refusal.msg.contains("缓冲区只能用在探针里"), "{refusal}");
    assert!(pack::encode(&q).is_none());
}

/// 按字节看文字：下标、问长度、切一段、说下标的理由、特性位，改动任何一处都拒。
#[test]
fn damaging_a_look_at_bytes_is_refused() {
    let text = "check t() -> Finding reads \"/etc/x\" budget steps 236, bytes 1K total { let Ok(text) = fs::read(\"/etc/x\", max: 1K) else { return Finding::skipped(\"读不了\"); }; let name = text.trim(); if name.len() > 8 { return Finding::hit(\"长\"); } for i in 0..name.len() { if name[i] == b'/' { return Finding::hit(\"有\"); } } let Some(head) = name.substr(0, 4) else { return Finding::pass(); }; if head == \"root\" { return Finding::hit(\"是\"); } Finding::pass() }";
    let p = wye_bounds::check_source(text, None).unwrap().0;
    // 预算是对着价目表手算的，一点不宽（算法见 wye-bounds/tests/rules.rs 里按字节看文字那几条）：
    //   读文件 74 步、1024 字节；let name 4 步，trim 扫 1024 字节；if 长度 10 步（len 不扫）；
    //   for 的头 4 步，判断过以后最多 8 圈，每圈 11 步（下标 1 步，不扫）；let … else 10 步（substr 不扫）；
    //   比 head 9 步，扫 4 + 4 字节（切出来的最长 4 字节，不是 name 的 8 字节）；结论 1 步。
    //   (74 + 4 + 10 + 4 + 8 × 11 + 10 + 9 + 1) × 64 + (63 + 1024) + (63 + 1024) + (63 + 8) = 15,045 粒，236 步。
    let ok = check(p.clone()).unwrap();
    assert_eq!((ok.steps(), ok.bytes()), (236, 1024));
    // `name[i]` 靠一条理由（i 比长度小）。
    assert_eq!(p.proofs.iter().map(|q| q.what).collect::<Vec<_>>(), [What::Index]);
    // 按字节看文字的是版本 9 的包，版本号后面是特性位；标成前面的版本（连特性位一起去掉也一样）读不通。
    let package = pack::encode(&p).unwrap();
    assert!(package.starts_with(b"WYE\0\x09\x02"));
    assert_eq!(admit(&package).unwrap().steps(), 236);
    for version in 0..9 {
        let mut old = package.clone();
        old[4] = version;
        assert!(admit(&old).is_err(), "{version}");
        old.remove(5);
        assert!(admit(&old).is_err(), "{version}");
        // 版本 7、8 后面还有一张不变式表：补上空的也不行。
        old.push(0);
        assert!(admit(&old).is_err(), "{version}");
    }
    for flags in [0, 1, 4, 6, 0x42, 0x82, 0xff] {
        let mut odd = package.clone();
        odd[5] = flags;
        assert!(admit(&odd).is_err(), "{flags}");
    }
    // 两位都是 1：最后要多一张不变式表，没有就是缺字节。补一张空的，是另一个程序（关系里算上可变的变量）——
    // 这里没有可变的整数，算不算都一样，照样放行、一步不差。和版本 4 的程序写成版本 7 是一回事。
    let mut both = package.clone();
    both[5] = 3;
    assert!(admit(&both).is_err());
    both.push(0);
    let moved = admit(&both).unwrap();
    assert!(moved.program().moving && moved.steps() == 236);

    let refused = |what: &str, layer: Layer, why: &str, edit: &dyn Fn(&mut Program)| {
        let mut q = p.clone();
        edit(&mut q);
        let refusal = check(q).expect_err(what);
        assert!(refusal.layer == layer && refusal.msg.contains(why), "{what}: {refusal}");
    };
    // 理由。
    refused("拿掉理由", Layer::Bounds, "下标可能超出文字的长度", &|q| q.proofs.clear());
    refused("理由不用任何关系", Layer::Bounds, "", &|q| q.proofs[0].terms.clear());
    refused("说成是上界", Layer::Bounds, "", &|q| q.proofs[0].what = What::Upper);
    refused("挪到后一个表达式上", Layer::Bounds, "", &|q| q.proofs[0].node += 1);
    refused("挪到前一个表达式上", Layer::Bounds, "", &|q| q.proofs[0].node -= 1);
    refused("式子的乘数是 0", Layer::Bounds, "乘数是 0", &|q| q.proofs[0].mu = 0);
    refused("同一条理由带两遍", Layer::Bounds, "", &|q| q.proofs.push(q.proofs[0].clone()));
    // 预算：少一步不行。
    refused("步数少一步", Layer::Bounds, "", &|q| q.contract.steps.as_mut().unwrap().value = 235);
    // 变量：被取下标的文字不能是可变的——它在理由里代表自己的长度。
    let local = |name: &str| p.locals.iter().position(|l| l.name == name).unwrap();
    let (whole, name, head, i) = (local("text"), local("name"), local("head"), local("i"));
    refused("文字放进可变的变量", Layer::Types, "下标用在了可变的文字变量上", &|q| q.locals[name].mutable = true);
    for other in [Ty::Int, Ty::Bool, Ty::option(Ty::Str), Ty::seq(Ty::Str), Ty::array(Ty::Int, 8), Ty::array(Ty::Str, 8)] {
        refused("变量的类型换一个", Layer::Types, "", &|q| q.locals[name].ty = other.clone());
    }

    // 程序里的每一处。
    let each = |what: &str, layer: Layer, why: &str, change: &dyn Fn(&mut Expr) -> bool| {
        let all = each_change(&p, &|part| match part {
            Part::Expr(e) => change(e),
            _ => false,
        });
        assert!(!all.is_empty(), "{what}");
        for q in all {
            let refusal = check(q).expect_err(what);
            assert!(refusal.layer == layer && refusal.msg.contains(why), "{what}: {refusal}");
        }
    };
    let (whole, name, head, i) = (whole as u32, name as u32, head as u32, i as u32);
    let set = |e: &mut Expr, n: i64| match &mut e.kind {
        ExprKind::Index(_, index) => {
            index.kind = ExprKind::Int(n);
            true
        }
        _ => false,
    };
    // 写死的下标：循环里只知道 i 比长度小、i 不是负数——长度至少是 1，再多就说不上了。
    each("下标写成 1", Layer::Bounds, "下标可能超出文字的长度", &|e| set(e, 1));
    each("下标写成 8", Layer::Bounds, "下标可能超出文字的长度", &|e| set(e, 8));
    each("下标是负数", Layer::Bounds, "下标可能是负数", &|e| set(e, -1));
    each("下标多一", Layer::Bounds, "下标可能超出文字的长度", &|e| match &mut e.kind {
        ExprKind::Index(_, index) => {
            let at = index.at;
            let int = |kind| Box::new(Expr { ty: Ty::Int, kind, at });
            index.kind = ExprKind::Binary(wye_core::ir::BinOp::Add, int(ExprKind::Local(i)), int(ExprKind::Int(1)));
            true
        }
        _ => false,
    });
    // 取另一段文字的下标：i 比 name 的长度小，不说明它比别的文字的长度小。
    each("取整个文件的下标", Layer::Bounds, "", &|e| match &mut e.kind {
        ExprKind::Index(id, _) => {
            *id = whole;
            true
        }
        _ => false,
    });
    for other in [i, u32::MAX] {
        each("取不是文字的东西的下标", Layer::Types, "", &|e| match &mut e.kind {
            ExprKind::Index(id, _) => {
                *id = other;
                true
            }
            _ => false,
        });
    }
    each("下标不是数", Layer::Types, "", &|e| match &mut e.kind {
        ExprKind::Index(_, index) => {
            **index = Expr { ty: Ty::Bool, kind: ExprKind::Bool(true), at: index.at };
            true
        }
        _ => false,
    });
    each("取出来的说成是文字", Layer::Types, "", &|e| match &e.kind {
        ExprKind::Index(..) => {
            e.ty = Ty::Str;
            true
        }
        _ => false,
    });
    // 问长度、切一段。
    each("问长度的换成数组的那一个", Layer::Types, "", &|e| match &mut e.kind {
        ExprKind::Call(f @ Func::StrLen, _) => {
            *f = Func::ArrayLen;
            true
        }
        _ => false,
    });
    each("长度说成是文字", Layer::Types, "", &|e| match &e.kind {
        ExprKind::Call(Func::StrLen, _) => {
            e.ty = Ty::Str;
            true
        }
        _ => false,
    });
    each("问一个数的长度", Layer::Types, "", &|e| match &mut e.kind {
        ExprKind::Call(Func::StrLen, args) => {
            args[0] = Expr { ty: Ty::Int, kind: ExprKind::Local(i), at: args[0].at };
            true
        }
        _ => false,
    });
    for drop in [0, 1, 2] {
        each("切一段少一个参数", Layer::Types, "", &|e| match &mut e.kind {
            ExprKind::Call(Func::StrSubstr, args) => {
                args.remove(drop);
                true
            }
            _ => false,
        });
    }
    for at in [1, 2] {
        each("切一段的参数不是数", Layer::Types, "", &|e| match &mut e.kind {
            ExprKind::Call(Func::StrSubstr, args) => {
                args[at] = Expr { ty: Ty::Str, kind: ExprKind::Local(head), at: args[at].at };
                true
            }
            _ => false,
        });
    }
    each("切出来的直接当文字", Layer::Types, "", &|e| match &e.kind {
        ExprKind::Call(Func::StrSubstr, _) => {
            e.ty = Ty::Str;
            true
        }
        _ => false,
    });
    // 判断放宽一个字节：循环多转一圈，步数不够了。
    each("长度的判断放宽", Layer::Bounds, "", &|e| match &mut e.kind {
        ExprKind::Int(8) => {
            e.kind = ExprKind::Int(9);
            true
        }
        _ => false,
    });
    // 下标写成 0 是另一个守规矩的程序（进了循环，文字就不是空的；原来那条理由加上“i 不是负数”正好说明这件事）：照样放行，一步不差。
    let zero = each_change(&p, &|part| match part {
        Part::Expr(e) => set(e, 0),
        _ => false,
    });
    assert_eq!(zero.len(), 1);
    assert_eq!(check(zero.into_iter().next().unwrap()).unwrap().steps(), 236);
    // 切得短一点也是守规矩的程序：照样放行。后面那次比较少扫一个字节，不到一步，步数凑巧一样。
    // 切得和 name 一样长、更长：要的字节数不比 name 短，切出来的就当成 name 的一部分，和 trim 一样记在整个文件名下——
    // 比一次按 1024 字节收：(200 × 64 + 1087 + 1087 + 63 + 1024 + 4) 粒是 252 步，预算不够。
    for (len, steps) in [(3, Some(236)), (7, Some(236)), (8, None), (9, None)] {
        let other = each_change(&p, &|part| match part {
            Part::Expr(Expr { kind: ExprKind::Call(Func::StrSubstr, args), .. }) => {
                args[2].kind = ExprKind::Int(len);
                true
            }
            _ => false,
        });
        assert_eq!(other.len(), 1);
        match (check(other.into_iter().next().unwrap()), steps) {
            (Ok(admitted), Some(steps)) => assert_eq!(admitted.steps(), steps, "{len}"),
            (Err(refusal), None) => assert!(refusal.layer == Layer::Bounds && refusal.msg == "最坏要 252 步，契约只给了 236 步", "{len}: {refusal}"),
            (got, _) => panic!("{len}: {got:?}"),
        }
    }
    let _ = name;
}

/// 契约里写的关系也是程序的一部分：写得不成样子的在类型那一层拒，守不住的在预算那一层拒。
#[test]
fn damaging_a_relation_in_a_contract_is_refused() {
    let text = "fn between(n: Int, lo: Int, hi: Int) -> Int requires lo <= hi ensures result >= lo && result <= hi { if n < lo { return lo; } if n > hi { return hi; } n }
                check t() -> Finding budget steps 100 total { if between(7, 1, 9) == 7 { } Finding::pass() }";
    let (p, _, _) = wye_bounds::check_source(text, None).unwrap();
    let c = p.funcs[0].contract.clone().unwrap();
    let shape = |rels: &[Rel]| rels.iter().map(|r| (r.terms.clone(), r.result, r.constant)).collect::<Vec<_>>();
    assert_eq!((c.needs.clone(), c.ensures), (vec![Need::Any; 3], None));
    assert_eq!(shape(&c.relations), [(vec![(1, 1), (2, -1)], 0, 0)]);
    assert_eq!(shape(&c.promises), [(vec![(1, 1)], -1, 0), (vec![(2, -1)], 1, 0)]);
    // 三处交出值，每处两条保证。
    assert_eq!(p.proofs.len(), 6);
    assert!(pack::encode(&p).unwrap().starts_with(b"WYE\0\x03"));
    let ok = check(p.clone()).unwrap();

    let with = |edit: &dyn Fn(&mut FnContract)| {
        let mut q = p.clone();
        edit(q.funcs[0].contract.as_mut().unwrap());
        check(q)
    };
    let refused = |what: &str, edit: &dyn Fn(&mut FnContract), layer: Layer, why: &str| {
        let refusal = with(edit).expect_err(what);
        assert!(refusal.layer == layer && refusal.msg.contains(why), "{what}: {refusal}");
    };
    // 写得不成样子。
    let odd = "有一条关系不成样子";
    refused("参数没有按先后排", &|c| c.relations[0].terms.reverse(), Layer::Types, odd);
    refused("同一个参数出现两次", &|c| c.relations[0].terms[0].0 = 2, Layer::Types, odd);
    refused("系数是 0", &|c| c.relations[0].terms[1].1 = 0, Layer::Types, odd);
    refused("没有这个参数", &|c| c.relations[0].terms[1].0 = 3, Layer::Types, odd);
    refused("要求里提到结果", &|c| c.relations[0].result = 1, Layer::Types, odd);
    refused("要求里只提一个参数", &|c| _ = c.relations[0].terms.pop(), Layer::Types, odd);
    refused("保证里没提结果", &|c| c.promises[0].result = 0, Layer::Types, odd);
    refused("保证里没提参数", &|c| c.promises[1].terms.clear(), Layer::Types, odd);
    refused("关系太多", &|c| c.relations = vec![c.relations[0].clone(); 17], Layer::Types, "关系太多");
    // 守不住的：要求比调用的地方给的严；保证比函数交出来的严；要求松了，函数里靠它说明的保证就说明不了了。
    refused("要求严了：给的是 1 和 9", &|c| c.relations[0].constant = 9, Layer::Bounds, "不满足它要求的关系");
    refused("保证严了", &|c| c.promises[0].constant = 1, Layer::Bounds, "不满足它保证的关系");
    refused("要求松了", &|c| c.relations[0].constant = -5, Layer::Bounds, "不满足它保证的关系");
    // 少一条保证：说明它的那几条理由就没有人查了。
    refused("少一条保证", &|c| _ = c.promises.pop(), Layer::Bounds, "没有用上");
    // 要求严一点、给的参数还满足（1 + 8 <= 9）：是另一个守规矩的程序。
    let stricter = with(&|c| c.relations[0].constant = 8).unwrap();
    assert_eq!(stricter.steps(), ok.steps());

    // 提到的参数不是整数。
    let text = "fn pick(s: Str max 10, a: Int, b: Int) -> Int requires a <= b { if s.is_empty() { a } else { b } }
                check t() -> Finding budget steps 100 total { if pick(\"x\", 1, 2) == 0 { } Finding::pass() }";
    let (mut q, _, _) = wye_bounds::check_source(text, None).unwrap();
    assert!(check(q.clone()).is_ok());
    q.funcs[0].contract.as_mut().unwrap().relations[0].terms[0].0 = 0;
    let refusal = check(q).expect_err("文字参数");
    assert!(refusal.layer == Layer::Types && refusal.msg.contains(odd), "{refusal}");
    // 交出来的不是整数，却保证了关系。
    let text = "fn same(a: Int, b: Int) -> Bool requires a <= b { a == b }
                check t() -> Finding budget steps 100 total { if same(1, 2) { } Finding::pass() }";
    let (mut q, _, _) = wye_bounds::check_source(text, None).unwrap();
    q.funcs[0].contract.as_mut().unwrap().promises.push(Rel { terms: vec![(0, 1)], result: -1, constant: 0, at: Default::default() });
    let refusal = check(q).expect_err("不是整数的结果");
    assert!(refusal.layer == Layer::Types && refusal.msg.contains("对结果的保证不成样子"), "{refusal}");
}

/// 预算少一步、少一个字节、不写、去掉 `total`，读取的上限改大：一个都不放行。正好够的放行。
#[test]
fn changing_any_limit_is_refused() {
    let mut raised = 0;
    for (name, p) in examples() {
        let ok = check(p.clone()).unwrap();
        let with = |edit: &dyn Fn(&mut Program)| {
            let mut copy = p.clone();
            edit(&mut copy);
            check(copy)
        };
        let steps = |p: &mut Program, n| p.contract.steps.as_mut().unwrap().value = n;
        assert!(with(&|p| steps(p, ok.steps())).is_ok(), "{name}");
        let mut cuts: Vec<chitin::Refusal> = vec![
            with(&|p| steps(p, ok.steps() - 1)).expect_err(&name),
            with(&|p| steps(p, 0)).expect_err(&name),
            with(&|p| p.contract.steps = None).expect_err(&name),
            with(&|p| p.contract.total = false).expect_err(&name),
        ];
        if ok.bytes() > 0 {
            assert!(with(&|p| p.contract.bytes.as_mut().unwrap().value = ok.bytes()).is_ok(), "{name}");
            cuts.push(with(&|p| p.contract.bytes.as_mut().unwrap().value = ok.bytes() - 1).expect_err(&name));
            cuts.push(with(&|p| p.contract.bytes = None).expect_err(&name));
        }
        // 每一处 `max:` 都翻倍。
        for changed in each_change(&p, &|part| match part {
            Part::Expr(Expr { kind: ExprKind::Call(Func::FsRead | Func::FsReadDir, args), .. }) => {
                if let ExprKind::Int(n) = &mut args[1].kind {
                    *n *= 2;
                }
                true
            }
            _ => false,
        }) {
            raised += 1;
            cuts.push(check(changed).expect_err(&name));
        }
        assert!(cuts.iter().all(|r| r.layer == Layer::Bounds), "{name}: {cuts:?}");
    }
    assert!(raised >= 8, "{raised}");
}

/// 去掉 `match` 的任何一支、把 `let … else` 的 else 去掉、把变量换成别的编号：
/// 可能还是一个守规矩的程序，但绝大多数不是；不管怎样都不能崩。
#[test]
fn structural_damage_never_crashes() {
    let (mut tried, mut refused) = (0, 0);
    for (_, p) in examples() {
        let mut damaged = each_change(&p, &|part| match part {
            Part::Expr(Expr { kind: ExprKind::Match(_, arms), .. }) => arms.pop().is_some(),
            Part::Expr(Expr { kind: ExprKind::Call(_, args), .. }) => args.pop().is_some(),
            _ => false,
        });
        for by in [1, 2, 1000] {
            damaged.extend(each_change(&p, &|part| match part {
                Part::Expr(Expr { kind: ExprKind::Local(id), .. }) | Part::Pat(Pat::Bind(id)) => {
                    *id += by;
                    true
                }
                Part::Pat(p @ Pat::Variant(..)) => {
                    *p = Pat::Wild;
                    true
                }
                _ => false,
            }));
        }
        damaged.extend(each_change(&p, &|part| match part {
            Part::Expr(e @ Expr { kind: ExprKind::Return(_), .. }) => {
                e.kind = ExprKind::Break;
                true
            }
            _ => false,
        }));
        for d in damaged {
            tried += 1;
            refused += u32::from(check(d).is_err());
        }
    }
    // 有些改动本来就还守规矩：结论一样的几支里去掉模式、把 return 换成同样会离开的 break。
    assert!(tried > 300 && refused * 20 > tried * 17, "{refused} / {tried}");
}

/// 随便改包里的字节。放行的也得是一个编码规矩、预算够用的程序。
#[test]
fn damaged_packages_never_crash() {
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = |n: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed % n as u64) as usize
    };
    let packages: Vec<Vec<u8>> = examples().iter().map(|(_, p)| pack::encode(p).unwrap()).collect();
    let (mut tried, mut admitted) = (0, 0);
    // 都在一条自己开的线程上做，省得每次开一条。
    chitin::stack::on_own_stack(|| {
        let mut one = |bytes: &[u8]| {
            tried += 1;
            if let Ok(a) = chitin::admit_on_this_stack(bytes) {
                admitted += 1;
                assert_eq!(pack::encode(a.program()).as_deref(), Some(bytes), "同一个程序有两种编码");
                assert!(a.steps() <= a.program().contract.steps.unwrap().value);
            }
        };
        for p in &packages {
            // 每个位置：截断；每一位翻一次。
            for at in 0..p.len() {
                one(&p[..at]);
                for bit in 0..8 {
                    let mut copy = p.clone();
                    copy[at] ^= 1 << bit;
                    one(&copy);
                }
            }
            // 随机：改几个字节、挖掉一段、把别的包的一段接进来。
            for _ in 0..2_000 {
                let mut copy = p.clone();
                match next(3) {
                    0 => (0..1 + next(4)).for_each(|_| {
                        let at = next(copy.len());
                        copy[at] = next(256) as u8;
                    }),
                    1 => {
                        let from = next(copy.len());
                        let to = (from + next(8)).min(copy.len());
                        copy.drain(from..to);
                    }
                    _ => {
                        let other = &packages[next(packages.len())];
                        let from = next(other.len());
                        let piece = &other[from..(from + next(24)).min(other.len())];
                        let at = next(copy.len());
                        copy.splice(at..at, piece.iter().copied());
                    }
                }
                one(&copy);
            }
        }
        // 完全随机的一串字节，接在正确的头后面。
        for _ in 0..20_000 {
            let mut junk = b"WYE\0\0".to_vec();
            junk.extend((0..next(60)).map(|_| next(18) as u8));
            one(&junk);
        }
    })
    .unwrap();
    assert!(tried > 60_000 && admitted > 0, "{admitted} / {tried}");
    assert!(admit(&packages[0]).is_ok());
}

/// 自己定义的类型：类型表、造值、取成员、模式，改动任何一处都拒。
#[test]
fn damaging_an_own_type_is_refused() {
    use std::sync::Arc;
    use wye_core::stdlib::{Field, Variant};
    use wye_core::ty::{TypeDef, VariantDef};
    let text = "enum Kind { Nil, Num(Int), Name(Str), Both(Str, Int) } struct Token { kind: Kind, at: Int } check t() -> Finding budget steps 41 total { let k = Kind::Both(\"a\", 2); let t = Token { kind: k, at: 7 }; let Token { kind: inner, at: pos } = t; if pos > t.at { } match inner { Kind::Nil => {} Kind::Num(n) => { if n > 0 { } } Kind::Name(s) => { if s.is_empty() { } } Kind::Both(s, n) => { if s.is_empty() && n > 0 { } } } Finding::pass() }";
    let p = wye_bounds::check_source(text, None).unwrap().0;
    // 预算是对着价目表手算的，一点不宽（算式见 wye-bounds/tests/rules.rs 里自己定义的类型那一条）。
    assert_eq!(check(p.clone()).unwrap().steps(), 41);
    // 用了自己定义的类型的是版本 9 的包，特性位里是第 2 位（值 4）。去掉那一位、添上别的位、标成前面的版本，都读不通。
    let package = pack::encode(&p).unwrap();
    assert!(package.starts_with(b"WYE\0\x09\x04"));
    assert_eq!(admit(&package).unwrap().steps(), 41);
    for flags in [0, 1, 2, 3, 5, 6, 7, 8, 12, 0x84] {
        let mut other = package.clone();
        other[5] = flags;
        assert!(admit(&other).is_err(), "{flags}");
    }
    for version in 0..9 {
        let mut old = package.clone();
        old[4] = version;
        assert!(admit(&old).is_err(), "{version}");
    }
    // 名字（类型的、各种情况的、成员的）不进包。
    for name in ["Kind", "Token", "Both", "kind"] {
        assert!(!package.windows(name.len()).any(|w| w == name.as_bytes()), "{name}");
    }

    let refused = |what: &str, layer: Layer, why: &str, edit: &dyn Fn(&mut Program)| {
        let mut q = p.clone();
        edit(&mut q);
        let refusal = check(q).expect_err(what);
        assert!(refusal.layer == layer && refusal.msg.contains(why), "{what}: {refusal}");
    };
    let def = |id: u32, variants: Vec<Vec<Ty>>| Arc::new(TypeDef::new(id, "", false, variants.into_iter().map(|fields| VariantDef { name: String::new(), fields, names: Vec::new() }).collect()).unwrap());
    let kind = || Ty::Def(p.types[0].clone());
    // 类型表。
    refused("拿掉类型表", Layer::Types, "", &|q| q.types.clear());
    refused("拿掉后一个类型", Layer::Types, "", &|q| drop(q.types.pop()));
    refused("两个类型换个位置", Layer::Types, "", &|q| q.types.swap(0, 1));
    refused("多带一个没有用到的类型", Layer::Types, "没有用到", &|q| q.types.push(def(2, vec![vec![Ty::Int]])));
    refused("同一个类型带两遍", Layer::Types, "", &|q| q.types.push(q.types[1].clone()));
    // 表里的定义换了，用到它的地方没换：提到的类型必须就是表里那个编号上的那一个。
    refused("表里的 Kind 少一种情况", Layer::Types, "", &|q| q.types[0] = def(0, vec![vec![], vec![Ty::Int], vec![Ty::Str]]));
    refused("表里的 Kind 多一种情况", Layer::Types, "", &|q| q.types[0] = def(0, vec![vec![], vec![Ty::Int], vec![Ty::Str], vec![Ty::Str, Ty::Int], vec![]]));
    refused("表里的 Kind 有一种情况换了成员的类型", Layer::Types, "", &|q| q.types[0] = def(0, vec![vec![], vec![Ty::Str], vec![Ty::Str], vec![Ty::Str, Ty::Int]]));
    refused("表里的 Token 换了成员的先后", Layer::Types, "", &|q| q.types[1] = def(1, vec![vec![Ty::Int, kind()]]));
    refused("表里的 Token 多一个成员", Layer::Types, "", &|q| q.types[1] = def(1, vec![vec![kind(), Ty::Int, Ty::Int]]));
    // 造不出来的定义：提到了排在自己后面的、自己、不是数据的东西、数组。
    assert!(TypeDef::new(0, "", false, vec![VariantDef { name: String::new(), fields: vec![Ty::Def(p.types[1].clone())], names: Vec::new() }]).is_err());
    assert!(TypeDef::new(1, "", false, vec![VariantDef { name: String::new(), fields: vec![Ty::Def(p.types[1].clone())], names: Vec::new() }]).is_err());
    for field in [Ty::Finding, Ty::Outcome, Ty::Change, Ty::Unit, Ty::seq(Ty::Str), Ty::array(Ty::Int, 2), Ty::option(Ty::Finding)] {
        assert!(TypeDef::new(2, "", false, vec![VariantDef { name: String::new(), fields: vec![field.clone()], names: Vec::new() }]).is_err(), "{field}");
    }

    // 程序里的每一处：造值、取成员、模式。
    let each = |what: &str, layer: Layer, why: &str, change: &dyn Fn(Part) -> bool| {
        let all = each_change(&p, change);
        assert!(!all.is_empty(), "{what}");
        for q in all {
            let refusal = check(q).expect_err(what);
            assert!(refusal.layer == layer && refusal.msg.contains(why), "{what}: {refusal}");
        }
    };
    each("造值说成后一种情况", Layer::Types, "", &|part| match part {
        Part::Expr(Expr { kind: ExprKind::Make(Variant::Of(k), _), .. }) => {
            *k += 1;
            true
        }
        _ => false,
    });
    each("造值说成前一种情况", Layer::Types, "", &|part| match part {
        Part::Expr(Expr { kind: ExprKind::Make(Variant::Of(k), _), .. }) if *k > 0 => {
            *k -= 1;
            true
        }
        _ => false,
    });
    each("造值少一个成员", Layer::Types, "", &|part| match part {
        Part::Expr(Expr { kind: ExprKind::Make(Variant::Of(_), items), .. }) => items.pop().is_some(),
        _ => false,
    });
    each("造值说成另一个类型", Layer::Types, "", &|part| match part {
        Part::Expr(e) if matches!(e.kind, ExprKind::Make(Variant::Of(_), _)) => {
            e.ty = Ty::Def(p.types[if e.ty == kind() { 1 } else { 0 }].clone());
            true
        }
        _ => false,
    });
    for other in [0, 2, u32::MAX] {
        each("取另一个成员", Layer::Types, "", &|part| match part {
            Part::Expr(Expr { kind: ExprKind::Field(_, Field::Part(i)), .. }) => {
                *i = other;
                true
            }
            _ => false,
        });
    }
    for step in 1..4 {
        each("模式说成另一种情况", Layer::Types, "", &|part| match part {
            Part::Pat(Pat::Variant(Variant::Of(k), _)) => {
                *k = (*k + step) % 4;
                true
            }
            _ => false,
        });
    }
    each("模式少一个成员", Layer::Types, "", &|part| match part {
        Part::Pat(Pat::Variant(Variant::Of(_), items)) => items.pop().is_some(),
        _ => false,
    });
    each("变量的类型换成另一个定义", Layer::Types, "", &|part| match part {
        Part::Ty(t) if matches!(t, Ty::Def(_)) => {
            *t = Ty::Def(p.types[if *t == kind() { 1 } else { 0 }].clone());
            true
        }
        _ => false,
    });

    // match 要写全：两种情况，两支说的却是同一种。
    let sides = wye_bounds::check_source("enum Side { Left, Right } check t() -> Finding budget steps 100 total { let s = Side::Left; match s { Side::Left => {} Side::Right => {} } Finding::pass() }", None).unwrap().0;
    let all = each_change(&sides, &|part| match part {
        Part::Expr(Expr { kind: ExprKind::Match(_, arms), .. }) => {
            arms[1].pat = arms[0].pat.clone();
            true
        }
        _ => false,
    });
    assert_eq!(all.len(), 1);
    for q in all {
        let refusal = check(q.clone()).expect_err("match 漏了一种情况");
        assert!(refusal.layer == Layer::Types && refusal.msg.contains("模式没有盖住 Side 的每一种情况"), "{refusal}");
        // 程序包里没有名字：从包里读出来的类型，说的是它在类型表里排第几。
        let said = admit(&pack::encode(&q).unwrap()).unwrap_err().to_string();
        assert!(said.contains("模式没有盖住 类型#0 的每一种情况"), "{said}");
    }

    // 类型对得上、数不一样：成员带着各自的范围，换一个成员取，圈数就变了。
    // let 5（语句、模式、造值、两个数）；for 的头 4（语句、数、取成员、变量）；3 圈，每圈 6（圈、模式、if、比较、变量、数）；结论 1。
    let pair = wye_bounds::check_source("struct Pair { left: Int, right: Int } check t() -> Finding budget steps 28 total { let p = Pair { left: 3, right: 9 }; for i in 0..p.left { if i > 5 { } } Finding::pass() }", None).unwrap().0;
    assert_eq!(check(pair.clone()).unwrap().steps(), 5 + 4 + 3 * 6 + 1);
    let all = each_change(&pair, &|part| match part {
        Part::Expr(Expr { kind: ExprKind::Field(_, Field::Part(i)), .. }) => {
            *i = 1;
            true
        }
        _ => false,
    });
    assert_eq!(all.len(), 1);
    for q in all {
        let refusal = check(q).expect_err("取另一个成员");
        assert!(refusal.layer == Layer::Bounds && refusal.msg.contains("步"), "{refusal}");
    }
}

/// 调用自己的函数（S25）：深度是哪个参数、它的范围、最多走几遍、走完了交出什么、每一处调用自己给的深度，改动任何一处都拒。
/// 它只有探针里能有，装不进程序包。
#[test]
fn damaging_a_function_that_calls_itself_is_refused() {
    let text = "fn count(n: Int, depth: Int) -> Int requires n >= 0 && n <= 100 && depth >= 0 && depth <= 8 ensures result >= 0 && result <= 9 decreases depth calls 16 else 0 { if depth <= 0 { return 0; } let rest = count(n, depth - 1); if rest >= 9 { return 9; } rest + 1 } probe t(line: Str max 64) -> Int budget steps 436 total { count(line.len(), 8) }";
    let p = wye_bounds::check_source(text, None).unwrap().0;
    // 预算是对着价目表手算的，一点不宽（算法见 wye-bounds/tests/rules.rs 里调用自己的函数那一条）：
    //   函数体走一遍 27 步，最多 16 遍；从外面调用 4 步。
    let ok = check(p.clone()).unwrap();
    assert_eq!((ok.steps(), ok.bytes()), (4 + 16 * 27, 0));
    // 执行的时候最多套几层：函数体 5 层（块 → if → 它的块 → return → 数字），9 层同时在跑，外面再 2 层。
    assert_eq!(ok.deep(), 9 * 5 + 2);
    assert!(p.uses_recursion() && pack::encode(&p).is_none());

    let refused = |what: &str, layer: Layer, why: &str, edit: &dyn Fn(&mut Program)| {
        let mut q = p.clone();
        edit(&mut q);
        let refusal = check(q).expect_err(what);
        assert!(refusal.layer == layer && refusal.msg.contains(why), "{what}: {refusal}");
    };
    let admitted = |what: &str, steps: u64, edit: &dyn Fn(&mut Program)| {
        let mut q = p.clone();
        edit(&mut q);
        q.contract.steps.as_mut().unwrap().value = steps;
        assert_eq!(check(q.clone()).unwrap_or_else(|e| panic!("{what}: {e}")).steps(), steps, "{what}");
        q.contract.steps.as_mut().unwrap().value = steps - 1;
        assert_eq!(check(q).expect_err(what).layer, Layer::Bounds, "{what}");
    };
    let int = |n: i64| Expr { ty: Ty::Int, at: Default::default(), kind: ExprKind::Int(n) };
    let local = |name: &str| p.locals.iter().position(|l| l.name == name).unwrap() as LocalId;
    let (n, depth, rest) = (local("n"), local("depth"), local("rest"));
    let var = |id: LocalId| Expr { ty: Ty::Int, at: Default::default(), kind: ExprKind::Local(id) };
    let recur = |q: &mut Program, edit: &dyn Fn(&mut wye_core::ir::Recur)| edit(q.funcs[0].recur.as_mut().unwrap());
    let needs = |q: &mut Program, k: usize, need: Need| q.funcs[0].contract.as_mut().unwrap().needs[k] = need;

    // 写明的那两样。
    refused("拿掉“最深几层、最多几次”", Layer::Types, "", &|q| q.funcs[0].recur = None);
    refused("深度指到参数外面", Layer::Types, "深度不是它的参数", &|q| recur(q, &|r| r.depth = 2));
    refused("深度指到另一个参数", Layer::Types, "深度的范围却没有写、或者写得不对", &|q| recur(q, &|r| r.depth = 0));
    // 另一个参数的范围也改成成样子的：这回是调用自己的那一处给的不是“它减一个数”。
    refused("深度指到另一个参数，范围也跟着改", Layer::Types, "给的深度不是“自己的深度减一个正的数字”", &|q| {
        recur(q, &|r| r.depth = 0);
        needs(q, 0, Need::Within(0, 8));
    });
    for calls in [0, (1 << 20) + 1, u64::MAX] {
        refused("最多走几遍不成样子", Layer::Types, "最多走几遍写得不对", &|q| recur(q, &|r| r.calls = calls));
    }
    refused("多许一遍，预算不跟着改", Layer::Bounds, "", &|q| recur(q, &|r| r.calls = 17));
    // 多一遍、少一遍是另一个守规矩的程序：步数正好差一遍函数体。
    admitted("多许一遍", 4 + 17 * 27, &|q| recur(q, &|r| r.calls = 17));
    admitted("少许一遍", 4 + 15 * 27, &|q| recur(q, &|r| r.calls = 15));
    admitted("最多的遍数", 4 + (1 << 20) * 27, &|q| recur(q, &|r| r.calls = 1 << 20));
    // 走完了交出的值。
    refused("交出的值不是写死的", Layer::Types, "不是写死的", &|q| recur(q, &|r| r.otherwise = var(n)));
    refused("交出的值是算出来的", Layer::Types, "不是写死的", &|q| recur(q, &|r| r.otherwise = Expr { ty: Ty::Int, at: Default::default(), kind: ExprKind::Binary(wye_core::ir::BinOp::Add, Box::new(int(1)), Box::new(int(1))) }));
    refused("交出的值类型不对", Layer::Types, "", &|q| recur(q, &|r| r.otherwise = Expr { ty: Ty::Bool, at: Default::default(), kind: ExprKind::Bool(true) }));
    refused("交出的值写着的类型不对", Layer::Types, "", &|q| recur(q, &|r| r.otherwise.ty = Ty::Bool));
    for out in [-1, 10, i64::MAX, i64::MIN] {
        refused("交出的值不守保证", Layer::Bounds, "", &|q| recur(q, &|r| r.otherwise = int(out)));
    }
    // 在保证的范围里的另一个值，是另一个守规矩的程序。
    admitted("交出另一个值", 4 + 16 * 27, &|q| recur(q, &|r| r.otherwise = int(9)));

    // 深度的范围。
    for need in [Need::Any, Need::Within(-1, 8), Need::Within(0, 65), Need::Within(0, i64::MAX), Need::Within(i64::MIN, 8), Need::Within(9, 8), Need::Max(8)] {
        refused("深度的范围不成样子", Layer::Types, "", &|q| needs(q, 1, need));
    }
    refused("深度的范围窄了：外面给的 8 进不来", Layer::Bounds, "", &|q| needs(q, 1, Need::Within(0, 7)));
    refused("深度的下限抬高了：调用自己的时候可能减到它下面", Layer::Bounds, "", &|q| needs(q, 1, Need::Within(1, 8)));
    refused("深度的范围只有一个数", Layer::Bounds, "", &|q| needs(q, 1, Need::Within(8, 8)));
    // 范围宽一点是另一个守规矩的程序：步数不变，执行的时候多几层。
    for top in [9, 64] {
        let mut q = p.clone();
        needs(&mut q, 1, Need::Within(0, top));
        let wider = check(q).unwrap();
        assert_eq!((wider.steps(), i64::from(wider.deep())), (436, (top + 1) * 5 + 2), "{top}");
    }
    refused("契约整个拿掉", Layer::Types, "", &|q| q.funcs[0].contract = None);

    // 调用自己的那一处：第二句 `let rest = count(n, depth - 1);`。
    let call = |q: &mut Program, edit: &dyn Fn(&mut Vec<Expr>)| {
        let Stmt::Let { init, .. } = &mut q.funcs[0].body.stmts[1] else { panic!() };
        let ExprKind::Invoke(0, args) = &mut init.kind else { panic!() };
        edit(args);
    };
    let minus = |a: Expr, b: Expr| Expr { ty: Ty::Int, at: Default::default(), kind: ExprKind::Binary(wye_core::ir::BinOp::Sub, Box::new(a), Box::new(b)) };
    let plus = |a: Expr, b: Expr| Expr { ty: Ty::Int, at: Default::default(), kind: ExprKind::Binary(wye_core::ir::BinOp::Add, Box::new(a), Box::new(b)) };
    for (what, given) in [
        ("深度原样传下去", var(depth)),
        ("深度加一", plus(var(depth), int(1))),
        ("深度加负一", plus(var(depth), int(-1))),
        ("深度减零", minus(var(depth), int(0))),
        ("深度减负一", minus(var(depth), int(-1))),
        ("深度减一个变量", minus(var(depth), var(n))),
        ("拿别的参数减一", minus(var(n), int(1))),
        ("一减深度", minus(int(1), var(depth))),
        ("写死一个数", int(0)),
        ("减两回", minus(minus(var(depth), int(1)), int(1))),
    ] {
        refused(what, Layer::Types, "给的深度不是“自己的深度减一个正的数字”", &|q| call(q, &|args| args[1] = given.clone()));
    }
    refused("深度减二：可能减到下限以下", Layer::Bounds, "", &|q| call(q, &|args| args[1] = minus(var(depth), int(2))));
    refused("深度减得太多", Layer::Bounds, "", &|q| call(q, &|args| args[1] = minus(var(depth), int(i64::MAX))));
    refused("别的参数不满足要求", Layer::Bounds, "", &|q| call(q, &|args| args[0] = plus(var(n), int(1))));
    refused("少给一个参数", Layer::Types, "", &|q| call(q, &|args| _ = args.pop()));
    refused("函数体里不再调用自己", Layer::Types, "函数体里却没有调用", &|q| {
        let Stmt::Let { init, .. } = &mut q.funcs[0].body.stmts[1] else { panic!() };
        *init = int(0);
    });
    // 先看深度够不够减的那一句。
    refused("拿掉看深度的那一句", Layer::Bounds, "", &|q| _ = q.funcs[0].body.stmts.remove(0));
    refused("看深度的那一句比的数小了", Layer::Bounds, "", &|q| {
        let Stmt::Expr(e) = &mut q.funcs[0].body.stmts[0] else { panic!() };
        let ExprKind::If(cond, ..) = &mut e.kind else { panic!() };
        let ExprKind::Binary(_, _, zero) = &mut cond.kind else { panic!() };
        **zero = int(-1);
    });
    // 调用自己交回来的数只知道保证的范围：拿掉把 9 拦住的那一句，交出去的就可能是 10。
    refused("拿掉把结果拦住的那一句", Layer::Bounds, "", &|q| _ = q.funcs[0].body.stmts.remove(2));
    refused("保证窄了", Layer::Bounds, "", &|q| q.funcs[0].contract.as_mut().unwrap().ensures.as_mut().unwrap().hi = 8);
    // 不写保证是另一个守规矩的程序：交回来的数什么都可能，可是过了“不小于 9 就交出 9”那一句，加 1 溢不出去。
    admitted("不写保证", 436, &|q| q.funcs[0].contract.as_mut().unwrap().ensures = None);
    // 那一句也拿掉就不行了。
    refused("不写保证，也不拦", Layer::Bounds, "", &|q| {
        q.funcs[0].contract.as_mut().unwrap().ensures = None;
        q.funcs[0].body.stmts.remove(2);
    });
    assert!(rest > depth);

    // 从外面调用的那一处。
    let entry = |q: &mut Program, edit: &dyn Fn(&mut Vec<Expr>)| {
        let Some(tail) = &mut q.body.tail else { panic!() };
        let ExprKind::Invoke(0, args) = &mut tail.kind else { panic!() };
        edit(args);
    };
    refused("从外面给的深度大了", Layer::Bounds, "", &|q| entry(q, &|args| args[1] = int(9)));
    refused("从外面给的深度是负的", Layer::Bounds, "", &|q| entry(q, &|args| args[1] = int(-1)));
    // 给小一点的深度是另一个守规矩的程序，步数不变：账是照契约算的。
    admitted("从外面给的深度小一点", 436, &|q| entry(q, &|args| args[1] = int(0)));
    refused("步数少一步", Layer::Bounds, "", &|q| q.contract.steps.as_mut().unwrap().value = 435);

    // 只有探针里能有：同一个函数放进检查里，类型那一层就拒。
    let mut q = wye_bounds::check_source("fn count(n: Int, depth: Int) -> Int requires n >= 0 && n <= 100 && depth >= 0 && depth <= 8 ensures result >= 0 && result <= 9 { if depth <= 0 { return 0; } let rest = n; if rest >= 9 { return 9; } rest + 1 } check t() -> Finding budget steps 1000 total { if count(3, 8) > 0 { } Finding::pass() }", None).unwrap().0;
    assert!(check(q.clone()).is_ok() && pack::encode(&q).is_some());
    // 检查自己没有变量，函数的 n、depth 就是 $0、$1。
    let Stmt::Let { init, .. } = &mut q.funcs[0].body.stmts[1] else { panic!() };
    *init = Expr { ty: Ty::Int, at: Default::default(), kind: ExprKind::Invoke(0, vec![var(0), minus(var(1), int(1))]) };
    q.funcs[0].recur = Some(wye_core::ir::Recur { depth: 1, calls: 16, otherwise: int(0) });
    assert!(pack::encode(&q).is_none(), "调用自己的函数装不进程序包");
    let refusal = check(q).expect_err("放进检查里");
    assert!(refusal.layer == Layer::Types && refusal.msg.contains("调用自己的函数只能用在探针里"), "{refusal}");
    // 公理没有函数体，谈不上调用自己。
    let trusting = wye_bounds::check_source("axiom fn width(n: Int) -> Int requires n >= 0 && n <= 8 budget steps 5; probe t(line: Str max 8) -> Int budget steps 8 total { width(line.len()) }", None).unwrap().0;
    let mut q = trusting.clone();
    q.funcs[0].recur = Some(wye_core::ir::Recur { depth: 0, calls: 4, otherwise: int(0) });
    let refusal = check(q).expect_err("公理写着会调用自己");
    assert!(refusal.layer == Layer::Types && refusal.msg.contains("是公理，却写着它会调用自己"), "{refusal}");
    // 不调用自己的函数写上这两样也不行。
    let plain = wye_bounds::check_source("fn same(n: Int) -> Int requires n >= 0 && n <= 8 { n } probe t(line: Str max 8) -> Int budget steps 4 total { same(line.len()) }", None).unwrap().0;
    let mut q = plain.clone();
    q.funcs[0].recur = Some(wye_core::ir::Recur { depth: 0, calls: 4, otherwise: int(0) });
    let refusal = check(q).expect_err("不调用自己却写着会");
    assert!(refusal.layer == Layer::Types && refusal.msg.contains("函数体里却没有调用"), "{refusal}");

    // 数组：同一时刻有几层在跑就有几份。一层 32 字节（变量 2 × 8，写出来的式子 2 × 8），9 层。
    let text = "fn down(n: Int, depth: Int) -> Int requires n >= 0 && n <= 100 && depth >= 0 && depth <= 8 decreases depth calls 16 else 0 { if depth <= 0 { return n; } let pair = [n, depth]; if pair.len() > 2 { return 0; } down(n, depth - 1) } probe t(line: Str max 64) -> Int budget steps 1000, bytes 288 total { down(line.len(), 8) }";
    let arrays = wye_bounds::check_source(text, None).unwrap().0;
    assert_eq!(check(arrays.clone()).unwrap().bytes(), 9 * 32);
    let mut q = arrays.clone();
    q.contract.bytes.as_mut().unwrap().value = 287;
    assert_eq!(check(q).expect_err("内存少一个字节").layer, Layer::Bounds);
    // 深度的范围宽一层，内存就多一份。
    let mut q = arrays.clone();
    q.funcs[0].contract.as_mut().unwrap().needs[1] = Need::Within(0, 9);
    assert_eq!(check(q.clone()).expect_err("多一层，内存不跟着改").layer, Layer::Bounds);
    q.contract.bytes.as_mut().unwrap().value = 320;
    assert_eq!(check(q).unwrap().bytes(), 10 * 32);

    // 执行的时候套得太深：函数体里一层套一层的 if 十四个、深度 0 到 64。前端在类型那一层拒；
    // 十三个的放行，再把深度的范围……它已经是最宽的了，所以换成往函数体里多套一层块。
    let nested = |k: usize| format!("fn down(n: Int, depth: Int) -> Int requires n >= 0 && n <= 100 && depth >= 0 && depth <= 64 decreases depth calls 16 else 0 {{ if depth <= 0 {{ return n; }} {}return down(n, depth - 1);{} n }} probe t(line: Str max 64) -> Int budget steps 10000 total {{ down(line.len(), 64) }}", "if n > 0 { ".repeat(k), " }".repeat(k));
    let deepest = wye_bounds::check_source(&nested(13), None).unwrap().0;
    assert_eq!(check(deepest.clone()).unwrap().deep(), 65 * (2 * 13 + 5) + 2);
    let mut q = deepest.clone();
    // 调用自己的那一处外面包一层块，再包一层：函数体就多两层，乘上 65 层就过了上限。
    fn innermost(e: &mut Expr) -> Option<&mut Expr> {
        match &mut e.kind {
            ExprKind::Return(inner) if matches!(inner.kind, ExprKind::Invoke(..)) => Some(&mut **inner),
            ExprKind::If(_, then, _) => then.stmts.iter_mut().filter_map(|s| if let Stmt::Expr(e) = s { Some(e) } else { None }).chain(then.tail.as_deref_mut()).find_map(innermost),
            _ => None,
        }
    }
    let Stmt::Expr(outer) = &mut q.funcs[0].body.stmts[1] else { panic!() };
    let call = innermost(outer).unwrap();
    for _ in 0..2 {
        let inner = std::mem::replace(call, int(0));
        *call = Expr { ty: Ty::Int, at: Default::default(), kind: ExprKind::Block(Block { stmts: Vec::new(), tail: Some(Box::new(inner)), ty: Ty::Int }) };
    }
    let refusal = check(q).expect_err("执行起来套得太深");
    assert!(refusal.layer == Layer::Types && refusal.msg.contains("执行起来套得太深"), "{refusal}");
}
