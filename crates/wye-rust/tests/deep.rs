//! 嵌套到上限的探针也写得出来：生成器的递归在几丁自己开的栈上跑，不会崩。

use wye_rust::{generate, Source};

#[path = "../../wye-bounds/tests/deep/mod.rs"]
mod deep;
use deep::{deepest, shape, SHAPES};

#[test]
fn the_deepest_probes_can_be_written_out() {
    let small = std::thread::Builder::new().stack_size(256 * 1024).spawn(|| {
        let mut done = 0;
        for name in SHAPES {
            // 修复写不成 Rust：它是节点解释执行的。
            if name == "fix" || name == "receipt" {
                let (program, ..) = wye_bounds::check_source(&shape(name, deepest(name)), None).unwrap();
                let fix = chitin::check(program).unwrap();
                assert!(generate(&[Source { file: name, probe: &fix }]).unwrap_err().contains("是一项修复，不是探针"));
                continue;
            }
            // 换成探针：给出一个数。故意写错的、碰系统的那两种不算。
            let text = shape(name, deepest(name)).replace("check t() -> Finding", "probe t(line: Str max 1) -> Int").replace("Finding::pass()", "0").replacen("{ ", "{ if line.is_empty() { } ", 1);
            let Ok((program, ..)) = wye_bounds::check_source(&text, None) else { continue };
            let probe = chitin::check(program).unwrap();
            assert!(generate(&[Source { file: name, probe: &probe }]).unwrap().contains("pub fn t<'a>"), "{name}");
            done += 1;
        }
        done
    });
    assert_eq!(small.unwrap().join().unwrap(), SHAPES.len() - 4);
}
