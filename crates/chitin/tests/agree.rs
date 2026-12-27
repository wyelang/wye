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
    assert_eq!(seen, 21);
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

/// 一定不会有的值（已知是 `None` 的 `Option` 里面的那段文字，已知是另一种情况的 enum 里带的值）拿去切：
/// 那一支走不到，切出来的当成空的，两边算的是同一个数。
///
/// 以前几丁把“接收者那段文字”当成参数里的头一段文字，这里拿到的是进程名（最长 64 字节），圈数就照 65 圈算，
/// 比前端多出十几倍：前端放行、几丁不放行。是随机生成器会造自己定义的类型以后才撞出来的。
///
/// 手算：外面固定 70 步（`let` 一句 1、`None` 1、`for` 一句 1、`for` 1、`host::procs()` 1 加碰系统 64、结论 1）；
/// 每圈 19 又 63/64 步（一圈 1、`match` 一句 1、`match` 1、`o` 1、模式两个节点 2、那一支的块 1、`for` 一句 1、`for` 1、
/// `split` 1、`v` 1、`p.name` 2、扫进程名 64 字节 1 步再加不足一步的 63/64、里面转一圈 1、`if` 一句 1、`if` 1、`is_empty` 1、`w` 1），
/// 4096 圈。70 + 4096 × (19 + 63/64) = 81,926。
#[test]
fn a_value_that_cannot_be_there_costs_the_same_on_both_sides() {
    const BODY: &str = "{ for w in v.split(p.name) { if w.is_empty() { } } }";
    let option = format!("check t() -> Finding sees procs budget steps 81926 total {{ let o: Option<Str> = None; for p in host::procs() {{ match o {{ Some(v) => {BODY} None => {{}} }} }} Finding::pass() }}");
    let own = format!("enum Kind {{ Nil, Name(Str) }} check t() -> Finding sees procs budget steps 81926 total {{ let o = Kind::Nil; for p in host::procs() {{ match o {{ Kind::Name(v) => {BODY} Kind::Nil => {{}} }} }} Finding::pass() }}");
    for text in [option, own] {
        let (program, _, bounds) = wye_bounds::check_source(&text, None).unwrap_or_else(|d| panic!("{}", d.msg));
        let admitted = admit(&pack::encode(&program).unwrap()).unwrap_or_else(|e| panic!("{e}\n{text}"));
        assert_eq!((admitted.steps(), bounds.steps()), (81_926, 81_926), "{text}");
        // 预算少一步，两边都拒。
        let short = text.replace("81926", "81925");
        assert!(wye_bounds::check_source(&short, None).is_err());
        assert_eq!(check(wye_types::check_source(&short).unwrap()).unwrap_err().layer, Layer::Bounds);
    }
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
    for (dir, layer, count) in [("../wye-perms/tests/bad", Layer::Perms, 88), ("../wye-bounds/tests/bad", Layer::Bounds, 118)] {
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
