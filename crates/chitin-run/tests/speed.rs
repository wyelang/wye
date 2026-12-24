//! 一步合多少时间。平时不跑（时间随机器变，不当断言）：
//! `cargo test --release -p chitin-run --test speed -- --ignored --nocapture`
//!
//! 挑的都是“一步里干活最多”的写法。结果用来定政策里的步数上限：上限 × 最贵的一步 = 一项检查最坏要跑多久。
//! 读文件的那几样单独看：读多少字节另有 `budget bytes` 管着，不会跟着步数一直涨。
//! 在 Linux 上会真的去读文件；别的系统上用内存里的。

use std::time::Instant;

use chitin::Admitted;
#[cfg(not(target_os = "linux"))]
use chitin_run::Sandbox;
use chitin_run::{run, Proc, System};
use wye_core::ir::Limit;
use wye_core::pack;

fn compile(contract: &str, body: &str) -> Admitted {
    let text = format!("check t() -> Finding {contract} budget steps 1 total {{ {body} Finding::pass() }}");
    let mut program = wye_types::check_source(&text).unwrap_or_else(|d| panic!("{}：{text}", d.msg));
    wye_bounds::prove(&mut program).unwrap();
    let worst = wye_bounds::measure(&program).unwrap_or_else(|d| panic!("{}：{text}", d.msg));
    program.contract.steps = Some(Limit { value: worst.steps, at: Default::default() });
    program.contract.bytes = Some(Limit { value: worst.bytes, at: Default::default() });
    chitin::admit(&pack::encode(&program).unwrap()).unwrap()
}

const SIZE: usize = 256 * 1024;

#[test]
#[ignore = "量时间用，结果看输出"]
fn how_long_is_a_step() {
    let dir = std::env::temp_dir().canonicalize().unwrap();
    let on_disk = cfg!(target_os = "linux");
    // 路径要合契约的规矩，所以 Windows 上用假的。
    let path = if on_disk { format!("{}/chitin-speed", dir.display()) } else { "/tmp/chitin-speed".to_string() };
    let read = format!("let Ok(t) = fs::read(\"{path}\", max: 256K) else {{ return Finding::skipped(\"x\"); }}; ");
    let reads = format!("reads \"{path}\"");
    let stats = format!("stats \"{path}\"");
    let lists = format!("reads \"{path}.d/\"");
    let times = |n: u32, body: &str| format!("for _ in 0..{n} {{ {body} }}");
    let fill = |unit: &[u8]| unit.iter().copied().cycle().take(SIZE).collect::<Vec<u8>>();

    let cases: Vec<(&str, &str, Vec<u8>, String)> = vec![
        ("什么都不做的循环", "", vec![], times(2_000_000, "")),
        ("整数运算", "", vec![], format!("let mut n = 0; {} if n > 0 {{ }}", times(500_000, "n += (7 * 3 - 1) / 2 % 5 & 3;"))),
        ("逐行、修剪、比开头", &reads, fill(b"PermitRootLogi yes\n"), format!("{read}for l in t.lines() {{ if l.trim().starts_with(\"PermitRootLogin\") {{ return Finding::hit(\"y\"); }} }}")),
        ("全是换行，逐行", &reads, fill(b"\n"), format!("{read}for l in t.lines() {{ if l.is_empty() {{ }} }}")),
        ("全是换行，取不到的那一行", &reads, fill(b"\n"), format!("{read}{}", times(30, "match t.lines().nth(9000000) { Some(_) => {}, None => {} }"))),
        ("全是分隔符，取不到的那一段", &reads, fill(b":"), format!("{read}{}", times(30, "match t.split(\":\").nth(9000000) { Some(_) => {}, None => {} }"))),
        ("两个字节的分隔符", &reads, fill(b":,"), format!("{read}{}", times(30, "match t.split(\":,\").nth(9000000) { Some(_) => {}, None => {} }"))),
        ("找一段总是差一点的文字", &reads, fill(b"a"), format!("{read}{}", times(100, "if t.contains(\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab\") { return Finding::hit(\"y\"); }"))),
        ("找一段一半对得上的文字", &reads, fill(b"ab"), format!("{read}{}", times(100, "if t.contains(\"babababababababbabababababababa\") { return Finding::hit(\"y\"); }"))),
        ("修剪一整片全角空格", &reads, "\u{3000}".repeat(SIZE / 3).into_bytes(), format!("{read}{}", times(100, "if !t.trim().is_empty() { }"))),
        ("不分大小写比较", &reads, fill(b"a"), format!("{read}{}", times(100, "if !t.eq_ignore_case(t) { }"))),
        ("反复读，全是坏字节", &reads, fill(b"\xff"), times(20, &format!("match fs::read(\"{path}\", max: 256K) {{ _ => {{}} }}"))),
        ("反复读，坏字节夹着汉字", &reads, fill("中\u{7f}".as_bytes()).iter().enumerate().map(|(i, b)| if i % 4 == 3 { 0xe4 } else { *b }).collect(), times(20, &format!("match fs::read(\"{path}\", max: 256K) {{ _ => {{}} }}"))),
        ("反复读一个空文件", &reads, vec![], times(20_000, &format!("match fs::read(\"{path}\", max: 1) {{ _ => {{}} }}"))),
        ("反复列一个有 256 个空文件的目录", &lists, vec![], times(100, &format!("match fs::read_dir(\"{path}.d/\", max: 1) {{ _ => {{}} }}"))),
        ("反复看权限", &stats, vec![], times(20_000, &format!("match fs::mode(\"{path}\") {{ _ => {{}} }}"))),
        ("反复看在不在", &stats, vec![], times(20_000, &format!("if fs::exists(\"{path}\") {{ }}"))),
        ("反复取进程名", "sees procs", vec![], times(100, "for p in host::procs() { if p.name.is_empty() { } }")),
        ("进程名和进程名比", "sees procs", vec![], times(100, "for p in host::procs() { if p.name == p.name { } }")),
    ];
    let procs: Vec<Proc> = (0..4096).map(|pid| Proc { pid, name: "n".repeat(64) }).collect();
    println!("{:>10} {:>12} {:>10}", "纳秒/步", "步数", "毫秒");
    let mut most: f64 = 0.0;
    let many: Vec<String> = (0..256).map(|i| format!("{path}.d/{i}")).collect();
    if on_disk {
        std::fs::create_dir_all(format!("{path}.d")).unwrap();
        many.iter().for_each(|f| std::fs::write(f, "").unwrap());
    }
    for (name, contract, content, body) in cases {
        let admitted = compile(contract, &body);
        #[cfg(target_os = "linux")]
        let system = {
            std::fs::write(&path, &content).unwrap();
            chitin_run::linux::Linux { listeners: Ok(vec![]), procs: Ok(procs.clone()) }
        };
        #[cfg(not(target_os = "linux"))]
        let system = Sandbox { files: many.iter().map(|f| (f.clone(), (vec![], 0o644))).chain([(path.clone(), (content, 0o644))]).collect(), procs: Some(procs.clone()), ..Sandbox::default() };
        let system: &(dyn System + Sync) = &system;
        let best = (0..3)
            .map(|_| {
                let start = Instant::now();
                let ran = run(&admitted, system);
                let spent = start.elapsed();
                assert!(ran.outcome.is_ok(), "{name}: {:?}", ran.outcome);
                (spent.as_nanos() as f64 / ran.steps as f64, ran.steps, spent.as_secs_f64() * 1000.0)
            })
            .min_by(|a, b| a.0.total_cmp(&b.0))
            .unwrap();
        if !name.starts_with("反复读") {
            most = most.max(best.0);
        }
        println!("{:>10.1} {:>12} {:>10.1}  {name}", best.0, best.1, best.2);
    }
    if on_disk {
        let _ = (std::fs::remove_file(&path), std::fs::remove_dir_all(format!("{path}.d")));
    }
    println!("跟着步数涨的里面，最贵的一步 {most:.0} 纳秒；两千万步最坏 {:.1} 秒", most / 50.0);
}
