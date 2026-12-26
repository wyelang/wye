//! 前端说的，几丁独立得出同样的结论。随机造的程序在 `chitin-run/tests/random.rs`。

use std::path::Path;

use chitin::{admit, check, Layer};
use wye_core::ir::Program;
use wye_core::pack;

fn wye_files(dir: &str) -> Vec<(String, String)> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join(dir);
    let mut out: Vec<_> = std::fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "wye"))
        .map(|p| (p.file_name().unwrap().to_string_lossy().into_owned(), std::fs::read_to_string(&p).unwrap()))
        .collect();
    out.sort();
    out
}

#[test]
fn every_example_is_admitted_with_the_same_numbers() {
    let mut seen = 0;
    for (name, text) in wye_files("../../examples") {
        let (program, _, bounds) = wye_bounds::check_source(&text, None).unwrap();
        let bytes = pack::encode(&program).unwrap();
        let admitted = admit(&bytes).unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_eq!((admitted.steps(), admitted.bytes()), (bounds.steps(), bounds.bytes()), "{name}");
        // 读出来再写一遍，一个字节都不差。
        assert_eq!(pack::encode(admitted.program()).unwrap(), bytes, "{name}");
        seen += 1;
    }
    assert_eq!(seen, 20);
}

/// 带契约的函数，几丁也是各核对一次：三十个函数一个把前一个调用两次，两边算出来的是同一个数，而且都不用走四十亿遍。
#[test]
fn contracted_functions_are_summed_up_the_same_way() {
    let fns: String = (1..=30).map(|k| format!("fn f{k}() -> Int ensures result >= 1 {{ f{}() + f{}() }} ", k - 1, k - 1)).collect();
    let text = format!("fn f0() -> Int ensures result == 1 {{ 1 }} {fns} check t() -> Finding budget steps 4_294_967_299 total {{ if f30() == 0 {{ }} Finding::pass() }}");
    let began = std::time::Instant::now();
    let (program, _, bounds) = wye_bounds::check_source(&text, None).unwrap_or_else(|d| panic!("{}", d.msg));
    let bytes = pack::encode(&program).unwrap();
    assert!(bytes.starts_with(b"WYE\0\x02"));
    let admitted = admit(&bytes).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!((admitted.steps(), bounds.steps()), (4_294_967_299, 4_294_967_299));
    assert!(began.elapsed() < std::time::Duration::from_secs(5), "{:?}", began.elapsed());
    // 预算少一步，两边都拒。
    let short = text.replace("4_294_967_299", "4_294_967_298");
    assert!(wye_bounds::check_source(&short, None).is_err());
    assert_eq!(check(wye_types::check_source(&short).unwrap()).unwrap_err().layer, Layer::Bounds);
}

/// 官网上那个程序的数，在这里再钉一次。
#[test]
fn the_program_on_the_website_costs_what_the_website_says() {
    let text = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/07_ssh_password_login.wye")).unwrap();
    assert_eq!(check(wye_types::check_source(&text).unwrap()).unwrap().steps(), 5_615_718);
}

/// 前端在权限、预算两层拦住的每一个负例：绕过那两层直接递给几丁，几丁也要拦住，而且是同一层拦的。
#[test]
fn what_the_front_end_refuses_chitin_refuses_too() {
    for (dir, layer, count) in [("../wye-perms/tests/bad", Layer::Perms, 84), ("../wye-bounds/tests/bad", Layer::Bounds, 109)] {
        let files = wye_files(dir);
        assert_eq!(files.len(), count, "{dir}");
        for (name, text) in files {
            let mut program: Program = wye_types::check_source(&text).unwrap();
            // 前端找到的理由（不够用的那些）也带上：几丁照样要拒。
            wye_bounds::prove(&mut program).unwrap();
            let refusal = check(program).expect_err(&name);
            assert_eq!(refusal.layer, layer, "{name}: {refusal}");
        }
    }
}
