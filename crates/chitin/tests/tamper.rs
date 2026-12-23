//! S5 的验收：核心表示里的类型、权限、上界改动任何一处，几丁都拒绝。再加上随便改字节的包：只能是放行或拒绝，不能崩。

use std::path::Path;

use chitin::{admit, check, Layer};
use wye_core::ir::{Block, Expr, ExprKind, Grant, Iter, Pat, Program, Stmt};
use wye_core::pack;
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
            Stmt::Assign { value, .. } => expr(value, f),
            Stmt::Expr(e) => expr(e, f),
        }
    }
    b.tail.iter_mut().for_each(|e| expr(e, f));
}

fn expr(e: &mut Expr, f: &mut dyn FnMut(Part)) {
    f(Part::Ty(&mut e.ty));
    f(Part::Expr(e));
    match &mut e.kind {
        ExprKind::Call(_, items) | ExprKind::Make(_, items) | ExprKind::Tuple(items) => items.iter_mut().for_each(|i| expr(i, f)),
        ExprKind::Field(inner, _) | ExprKind::Unary(_, inner) | ExprKind::Return(inner) => expr(inner, f),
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
        ExprKind::Int(_) | ExprKind::Str(_) | ExprKind::Bool(_) | ExprKind::Local(_) | ExprKind::Break | ExprKind::Continue => {}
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

/// 把程序里写着的每一个类型，挨个换成别的每一种：一个都不放行。
#[test]
fn changing_any_type_is_refused() {
    let others = [Ty::Int, Ty::Bool, Ty::Str, Ty::Unit, Ty::Never, Ty::Finding, Ty::FsError, Ty::Listener, Ty::Proc, Ty::option(Ty::Int), Ty::option(Ty::Str), Ty::result(Ty::Str, Ty::FsError), Ty::result(Ty::Int, Ty::FsError), Ty::seq(Ty::Str), Ty::seq(Ty::Listener), Ty::seq(Ty::Tuple(vec![Ty::Str, Ty::result(Ty::Str, Ty::FsError)])), Ty::Tuple(vec![Ty::Str, Ty::result(Ty::Str, Ty::FsError)]), Ty::Tuple(vec![Ty::Str, Ty::Str])];
    let mut tried = 0;
    for (name, p) in examples() {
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
        // 程序里每一个写着路径的地方。
        for changed in each_change(&p, &|part| match part {
            Part::Expr(Expr { kind: ExprKind::Str(s), .. }) if wye_core::rules::readable(s).is_ok() => {
                *s = "/etc/shadow-".into();
                true
            }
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
