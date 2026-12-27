//! 栈的账：嵌套到上限的程序，在只有四分之一大小的栈上也跑得完。
//!
//! 这里如果栈不够，测试进程会直接崩掉（`has overflowed its stack`），而不是报一条断言失败。
//! 看到这个，说明“深度上限 × 每层用量”超出了余量：要么调小 `MAX_DEPTH`，要么调大 `STACK`，
//! 要么把新加的递归改瘦。没开优化的构建每层用得最多，所以 `cargo test` 量的就是最坏情况。

use wye_syntax::stack::{with_stack, STACK};
use wye_syntax::{dump, Diag};

mod deep;
use deep::{deepest, shape, SHAPES};

/// 解析、查类型、查权限、算预算、把两棵树和卡片都印成文字、再把它们扔掉：全在当前这条线程的栈上。
fn everything(text: &str) -> Result<usize, Diag> {
    let file = wye_syntax::parser::parse_on_this_stack(text)?;
    let mut printed = dump::file(&file).pretty(100).len();
    let mut core = wye_types::check::check_on_this_stack(&file)?;
    let tree = wye_core::print::program(&core);
    printed += tree.pretty(100).len() + tree.compact().len();
    let card = wye_perms::check_on_this_stack(&core)?;
    printed += card.text().len() + card.line().len();
    // 找理由的那一遍也在这条栈上；找到的印出来。
    wye_bounds::prove_on_this_stack(&mut core);
    printed += wye_core::print::program(&core).compact().len();
    let bounds = wye_bounds::check_on_this_stack(&core)?;
    printed += wye_bounds::card(&card, &bounds).len() + wye_bounds::line(&card, &bounds).len() + bounds.steps() as usize;
    let copy = core.clone();
    drop(core);
    Ok(printed + copy.locals.len())
}

#[test]
fn the_deepest_programs_fit_in_a_quarter_of_the_stack() {
    let mut report = Vec::new();
    for name in SHAPES {
        let deepest = deepest(name);
        let text = shape(name, deepest);
        let outcome = with_stack(STACK / 4, || Ok(everything(&text)));
        let outcome = outcome.unwrap();
        // 不管通过还是被拒，结果要和在整条栈上跑的一样。
        let again = with_stack(STACK, || Ok(everything(&text))).unwrap();
        assert_eq!(outcome.as_ref().map_err(|d| d.msg.clone()), again.as_ref().map_err(|d| d.msg.clone()), "{name}");
        report.push(format!("{name}:{deepest}:{}", if outcome.is_ok() { "ok" } else { "err" }));
    }
    // 这些形状里只有两个是故意写错的（漏了情况的 match：自带的类型一个，自己定义的类型一个）；其余都要通过，否则量的就不是最深的那条路。
    let rejected: Vec<_> = report.iter().filter(|r| r.ends_with(":err")).map(|r| r.split(':').next().unwrap()).collect();
    assert_eq!(rejected, ["owngap", "gap"], "{report:?}");
}

#[test]
fn callers_with_a_small_stack_are_fine() {
    // 调用方只有 256 KB 的栈（比 Windows 主线程的 1 MB 还小得多）：公开的入口照样能用。
    let texts: Vec<String> = SHAPES.iter().map(|name| shape(name, deepest(name))).collect();
    let small = std::thread::Builder::new().stack_size(256 * 1024).spawn(move || {
        let mut passed = 0;
        for text in &texts {
            let file = wye_syntax::parse(text).expect("parse");
            let Ok(mut core) = wye_types::check(&file) else { continue };
            if wye_types::check_source(text).is_ok() && wye_perms::check(&core).is_ok() && wye_perms::check_source(text, None).is_ok() && wye_bounds::prove(&mut core).is_ok() && wye_bounds::check(&core).is_ok() && wye_bounds::check_source(text, None).is_ok() {
                passed += 1;
            }
        }
        passed
    });
    let passed = small.unwrap().join().expect("在小栈上崩了");
    assert_eq!(passed, SHAPES.len() - 2);
}
