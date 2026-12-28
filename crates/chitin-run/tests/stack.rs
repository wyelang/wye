//! 栈的账，几丁和解释器这一半：嵌套到上限的程序，解包、核对、执行都在四分之一大小的栈上跑完。
//!
//! 栈不够时测试进程会直接崩掉，不是断言失败。见 `wye-bounds/tests/stack.rs`。

#[path = "../../wye-bounds/tests/deep/mod.rs"]
mod deep;

use chitin::stack::{with_stack, STACK};
use chitin_run::{call_on_this_stack, stack_for, fix_on_this_stack, run_on_this_stack, Datum, Finding, Outcome, Sandbox};
use deep::{deepest, shape, SHAPES};
use wye_core::pack;

#[test]
fn the_deepest_programs_are_checked_and_run_in_a_quarter_of_the_stack() {
    let mut ran = 0;
    for name in SHAPES {
        let text = shape(name, deepest(name));
        let Ok(mut program) = wye_types::check_source(&text) else {
            // 只有这两个是故意写错的（漏了情况的 match）。
            assert!(name == "gap" || name == "owngap", "{name}");
            continue;
        };
        // 要靠变量之间的关系的那一种：理由是前端找的，跟着程序进包。
        wye_bounds::prove(&mut program).unwrap();
        let steps = with_stack(STACK / 4, move || -> Result<u64, String> {
            // 探针装不进程序包：直接交给几丁，再照探针的办法调用。给它一个字节，缓冲区里第 0 个就是 1。
            if program.is_probe() {
                let admitted = chitin::check_on_this_stack(program).map_err(|e| format!("{e}"))?;
                // 执行的那一半照它最多套几层留栈（调用自己的函数会比 256 层深），也只给四分之一。
                let (said, steps) = with_stack(stack_for(&admitted) / 4, || Ok::<_, String>(call_on_this_stack(&admitted, &["x"]))).unwrap()?;
                assert_eq!(said, Ok(Datum::Int(1)));
                assert!(steps <= admitted.steps());
                return Ok(steps);
            }
            let package = pack::encode(&program).ok_or("装不进程序包")?;
            drop(program);
            let admitted = chitin::admit_on_this_stack(&package).map_err(|e| format!("{e}"))?;
            // 修复走修复的入口：最里面那个动作真的做了，改动留下。
            if admitted.program().is_fix() {
                let mut sandbox = Sandbox::parse("mode /etc/a 0666\n").unwrap();
                let fixed = fix_on_this_stack(&admitted, &mut sandbox);
                assert_eq!((fixed.outcome, fixed.kept.len()), (Ok(Outcome::Done("d")), 1));
                assert!(fixed.steps <= admitted.steps());
                return Ok(fixed.steps);
            }
            let sandbox = Sandbox::default();
            let ran = run_on_this_stack(&admitted, &sandbox);
            assert_eq!(ran.outcome, Ok(Finding::Pass));
            assert!(ran.steps <= admitted.steps());
            Ok(ran.steps)
        })
        .unwrap();
        assert!(steps.as_ref().is_ok_and(|n| *n > 0), "{name}: {steps:?}");
        ran += 1;
    }
    assert_eq!(ran, SHAPES.len() - 2);
}

/// 没有经过前端、直接拼出来的程序包，可以比前端允许的深得多：解包的深度上限要先拦住它。
#[test]
fn a_package_nested_too_deep_is_refused_not_a_crash() {
    use wye_core::ir::{Expr, ExprKind, UnOp};
    let text = "check t() -> Finding budget steps 100000 total { if true { Finding::hit(\"x\") } else { Finding::pass() } }";
    for depth in [64, 100, 200, 250, 5_000, 100_000] {
        let mut program = wye_types::check_source(text).unwrap();
        let ExprKind::If(cond, ..) = &mut program.body.tail.as_mut().unwrap().kind else { panic!() };
        for _ in 0..depth {
            let inner = std::mem::replace(&mut **cond, Expr { ty: wye_core::ty::Ty::Bool, kind: ExprKind::Bool(true), at: Default::default() });
            **cond = Expr { ty: wye_core::ty::Ty::Bool, kind: ExprKind::Unary(UnOp::Not, Box::new(inner)), at: Default::default() };
        }
        // 编码和丢弃这棵树本身就要很多栈：给够。几丁那一步还是四分之一。
        let package = with_stack(STACK * 32, || {
            let package = pack::encode(&program);
            drop(program);
            package
        });
        let package = package.unwrap().unwrap();
        let steps = with_stack(STACK / 4, || -> Result<u64, String> {
            let admitted = chitin::admit_on_this_stack(&package).map_err(|e| e.to_string())?;
            Ok(run_on_this_stack(&admitted, &Sandbox::default()).steps)
        })
        .unwrap();
        if depth < pack::MAX_NEST as usize {
            // if 1、true 1、每个 `!` 1；走到的那一支 2。
            assert_eq!(steps, Ok(depth as u64 + 4), "{depth}");
        } else {
            assert!(steps.as_ref().is_err_and(|e| e.contains("套得太深")), "{depth}: {steps:?}");
        }
    }
}
