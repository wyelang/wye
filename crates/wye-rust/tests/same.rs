//! 生成的 Rust 和解释器说的是不是一回事：同一个探针、同一段文字，两边各跑一遍，结果必须一样。
//!
//! 探针有手写的（每种写法都用到）和随机造的。全部生成到一个文件里，真的拿 rustc 编译，再一次喂进去几千段文字。
//! 想多跑一些：`WYE_RANDOM=2000 cargo test --release -p wye-rust --test same`。

use std::fmt::Write as _;
use std::io::Write as _;
use std::path::Path;
use std::process::{Command, Stdio};

use chitin::Admitted;
use chitin_run::{call_on_this_stack, Datum, Stop};
use wye_core::ir::Limit;
use wye_rust::{generate, Source};

#[path = "../../chitin-run/tests/gen/mod.rs"]
mod gen;
use gen::{Gen, Rng};

/// 预算由这里补上：写成 `budget steps 1`，换成算出来的最坏步数。前端说可能溢出、没有上界的，给 `None`。
fn admit(text: &str) -> Option<Admitted> {
    admit_typed(text, wye_types::check_source(text))
}

fn admit_typed(text: &str, typed: Result<wye_core::ir::Program, wye_syntax::Diag>) -> Option<Admitted> {
    let mut program = match typed {
        Ok(p) => p,
        Err(d) if d.msg.contains("永远走不到") => return None,
        Err(d) => panic!("{}\n{text}", d.msg),
    };
    let at = Default::default();
    wye_bounds::prove(&mut program).unwrap();
    // 用了数组的探针要写内存预算，别的不许写。
    let arrays = program.uses_arrays();
    let Ok(worst) = wye_bounds::measure(&program) else {
        program.contract.steps = Some(Limit { value: u64::MAX, at });
        program.contract.bytes = arrays.then_some(Limit { value: u64::MAX, at });
        chitin::check(program).expect_err(text);
        return None;
    };
    assert_eq!(worst.bytes > 0, arrays, "{text}");
    program.contract.steps = Some(Limit { value: worst.steps, at });
    program.contract.bytes = arrays.then_some(Limit { value: worst.bytes, at });
    wye_bounds::check(&program).unwrap();
    let admitted = chitin::check(program).unwrap_or_else(|e| panic!("前端放行了，几丁没有：{e}\n{text}"));
    assert_eq!(admitted.steps(), worst.steps, "{text}");
    Some(admitted)
}

/// 手写的：每种写法至少一次。都是 `(p: Str max …) -> …`，一段文字进去。
const WRITTEN: &[&str] = &[
    // 各种字面量，包括最小的整数、要转义的文字。
    r#"probe literals(p: Str max 40) -> (Int, Int, Str, Bool, Str) budget steps 1 total { (-9223372036854775807 - 1, 9_223_372_036_854_775_807, "引号\" 反斜杠\\ 换行\n 制表\t {} $", p == "\0", "") }"#,
    // 名字撞上 Rust 的保留字，也撞上生成的代码自己用的名字。
    r#"probe final(p: Str max 40) -> Int budget steps 1 total { let box = p.trim(); let rt = if box.is_empty() { 1 } else { 2 }; let virtual = rt + 1; let x_1 = virtual; let x = x_1; x }"#,
    // 同名的变量，里外各一个。
    r#"probe shadow(p: Str max 40) -> (Int, Int) budget steps 1 total { let x = if p.is_empty() { 1 } else { 2 }; let y = { let x = x + 10; x }; let x = x + 100; (x, y) }"#,
    // 对空分隔符、按行、按段、取第几个。
    r#"probe cuts(p: Str max 80) -> (Option<Str>, Option<Str>, Option<Str>, Option<Str>, Option<(Str, Str)>) budget steps 1 total { (p.split("").nth(0), p.split("").nth(1), p.lines().nth(1), p.split(",,").nth(2), p.split_once("")) }"#,
    // 一串值存起来，走两遍；可变的一串值。
    r#"probe stored(p: Str max 80) -> (Int, Str) budget steps 1 total { let mut all = p.lines(); let first = all; let mut n = 0; let mut last = ""; for l in first { n += 1; last = l; all = l.split(","); } for l in first { if l.is_empty() { continue; } n += 1; } for w in all { n += 1; if w == "a" { break; } } (n, last) }"#,
    // match：多选一、守卫、嵌套、条件里改变量。
    r#"probe matching(p: Str max 40) -> Int budget steps 1 total { let mut seen = 0; let n = match p.parse_int() { Some(0) => 10, Some(-3 | 4 | 0x10) => 11, Some(n) if n > 5 && n < 100 => n, Some(_) => match p { "7" => 1, "一" | "二" => 2, _ => 3 }, None if p.starts_with("a") => 12, None => 13 }; match (p.is_empty(), n) { (true, _) => { seen = 1; } (false, 10 | 11) => { seen = 2; } _ => {} } n * 10 + seen }"#,
    // match 的条件里改的正是被 match 的那个变量：对的是改之前的值。
    r#"probe guard(p: Str max 40) -> (Int, Str) budget steps 1 total { let mut t = p; let n = match t { "x" => 0, a if { t = "y"; a.is_empty() } => 1, "x1" => 2, a if a == t => 3, _ => 4 }; (n, t) }"#,
    // 向零取整的除法和余数，负数，按位。
    r#"probe maths(p: Str max 40) -> (Int, Int, Int, Int, Int) budget steps 1 total { let Some(n) = p.trim().parse_int() else { return (0, 0, 0, 0, 0); }; if n < -1000 || n > 1000 { return (1, 1, 1, 1, 1); } (n / 7, n % 7, -n, n & 0o17, n | 8) }"#,
    // 范围：空的、倒着的、从负数开始；里面套着提前离开。
    r#"probe ranges(p: Str max 40) -> Int budget steps 1 total { let mut n = 0; for i in -3..4 { if i == 2 && p.is_empty() { return n; } for _ in 0..i { n += 1; } for _ in 5..i { n += 100; } } n }"#,
    // Result、Option 套元组；`None` 和 `Err` 都要写得出类型。
    r#"probe nested(p: Str max 40) -> Result<Option<(Int, (Str, Bool))>, Option<Str>> budget steps 1 total { let Some((k, v)) = p.split_once("=") else { let r: Result<Option<(Int, (Str, Bool))>, Option<Str>> = if p.is_empty() { Err(None) } else { Err(Some(p)) }; return r; }; match v.parse_int() { Some(n) => Ok(Some((n, (k, v.contains("0"))))), None => Ok(None) } }"#,
    // 短路：右边不该看的时候不看（看了也不会错，这里只看结果）；布尔之间的比较。
    r#"probe logic(p: Str max 40) -> (Bool, Bool, Bool, Bool) budget steps 1 total { let a = p.starts_with("a"); let b = p.ends_with("b"); (a && b || !a, a == b, a != b, p.eq_ignore_case("AbC") && !(a && !b)) }"#,
    // 自己定义的函数：函数里调用函数，在循环里提前交出值，同一个函数调用好几次。
    r#"fn clamp(n: Int, top: Int) -> Int { if n < 0 { return 0; } if n > top { return top; } n } fn word(line: Str, n: Int) -> Option<Str> { let mut at = 0; for w in line.split(" ") { if w.is_empty() { continue; } if at == clamp(n, 3) { return Some(w); } at += 1; } None } probe helpers(p: Str max 60) -> (Option<Str>, Option<Str>, Int) budget steps 1 total { (word(p, 0), word(p.trim(), 7), clamp(match p.parse_int() { Some(n) => n, None => -1 }, 9)) }"#,
    // 每一支都离开；最后没有值。
    r#"probe leaves(p: Str max 40) -> Bool budget steps 1 total { if p.is_empty() { return true; } else { match p.strip_prefix("no") { Some(_) => { return false; } None => { return p.contains("yes"); } } } }"#,
];

/// 用了模块的探针：函数写在另一个文件里，其中一个又调用了同一个模块里的另一个。
const WORDS: &str = r#"fn clamp(n: Int, top: Int) -> Int { if n < 0 { return 0; } if n > top { return top; } n }
fn word(line: Str, n: Int) -> Option<Str> { let mut at = 0; for w in line.split(" ") { if w.is_empty() { continue; } if at == clamp(n, 3) { return Some(w); } at += 1; } None }
fn unused(n: Int) -> Int { n }"#;
const IMPORTS: &str = r#"use words::{word, clamp};
probe imports(p: Str max 60) -> (Option<Str>, Option<Str>, Int) budget steps 1 total { (word(p, 0), word(p.trim(), 7), own(clamp(match p.parse_int() { Some(n) => n, None => -1 }, 9))) }
fn own(n: Int) -> Int { n + 1 }"#;

/// 印成一行。两边各写一份，写法必须一样。
fn show(d: &Datum) -> String {
    match d {
        Datum::Int(n) => n.to_string(),
        Datum::Bool(b) => b.to_string(),
        Datum::Str(s) => format!("{s:?}"),
        Datum::None => "None".into(),
        Datum::Some(x) => format!("Some({})", show(x)),
        Datum::Ok(x) => format!("Ok({})", show(x)),
        Datum::Err(x) => format!("Err({})", show(x)),
        Datum::Tuple(items) => format!("({})", items.iter().map(show).collect::<Vec<_>>().join(", ")),
    }
}

/// 专挑难对付的文字：不超过 `max` 字节，偶尔多一点点。
fn text(rng: &mut Rng, max: usize) -> String {
    const PARTS: [&str; 34] = ["", "a", "b", ",", ",,", ":", "::", " ", "\n", "\r\n", "\r", "\t", "=", "0", "7", "17", "-3", "+5", "9223372036854775808", "-9223372036854775808", "x", "yes", "no", "一", "二", "\u{3000}", "\0", "\"", "PermitRootLogin", "abc", "x:y:z", "a a a", "\u{feff}", "\\"];
    let mut out = String::new();
    let want = [0, 1, 2, max / 2, max, max, max + 3][rng.below(7)];
    while out.len() < want {
        out += PARTS[rng.below(PARTS.len())];
        if rng.chance(15) {
            break;
        }
    }
    // 多半不要超长：超长的只能测出“拒了”。
    if rng.chance(95) {
        while out.len() > max {
            out.pop();
        }
    }
    out
}

const HARNESS: &str = r#"
trait Show { fn show(&self) -> String; }
impl Show for i64 { fn show(&self) -> String { self.to_string() } }
impl Show for bool { fn show(&self) -> String { self.to_string() } }
impl Show for &str { fn show(&self) -> String { format!("{self:?}") } }
impl<T: Show> Show for Option<T> { fn show(&self) -> String { match self { None => "None".into(), Some(x) => format!("Some({})", x.show()) } } }
impl<T: Show, E: Show> Show for Result<T, E> { fn show(&self) -> String { match self { Ok(x) => format!("Ok({})", x.show()), Err(x) => format!("Err({})", x.show()) } } }
impl<A: Show, B: Show> Show for (A, B) { fn show(&self) -> String { format!("({}, {})", self.0.show(), self.1.show()) } }
impl<A: Show, B: Show, C: Show> Show for (A, B, C) { fn show(&self) -> String { format!("({}, {}, {})", self.0.show(), self.1.show(), self.2.show()) } }
impl<A: Show, B: Show, C: Show, D: Show> Show for (A, B, C, D) { fn show(&self) -> String { format!("({}, {}, {}, {})", self.0.show(), self.1.show(), self.2.show(), self.3.show()) } }
impl<A: Show, B: Show, C: Show, D: Show, E: Show> Show for (A, B, C, D, E) { fn show(&self) -> String { format!("({}, {}, {}, {}, {})", self.0.show(), self.1.show(), self.2.show(), self.3.show(), self.4.show()) } }
fn say<T: Show>(r: Result<T, made::Refused>) -> String { match r { Ok(x) => x.show(), Err(e) => format!("{e:?}") } }
fn main() {
    use std::io::Write;
    let input = std::io::read_to_string(std::io::stdin()).unwrap();
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    for line in input.lines() {
        let mut parts = line.split(' ');
        let which: usize = parts.next().unwrap().parse().unwrap();
        let texts: Vec<String> = parts.map(|hex| String::from_utf8((1..hex.len()).step_by(2).map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap()).collect()).unwrap()).collect();
        writeln!(out, "{}", go(which, &texts)).unwrap();
    }
}
"#;

#[test]
fn the_rust_and_the_interpreter_agree() {
    // 几万次调用都在这一条线程上做，不用每次开一条。
    chitin::stack::on_own_stack(compare).unwrap();
}

fn compare() {
    let count: u64 = std::env::var("WYE_RANDOM").ok().and_then(|n| n.parse().ok()).unwrap_or(120);
    let first: u64 = std::env::var("WYE_SEED").ok().and_then(|n| n.parse().ok()).unwrap_or(1);
    let mut probes: Vec<(String, Admitted)> = WRITTEN.iter().map(|t| (t.to_string(), admit(t).unwrap_or_else(|| panic!("手写的要能过：{t}")))).collect();
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/probes");
    for e in std::fs::read_dir(examples).unwrap() {
        let text = std::fs::read_to_string(e.unwrap().path()).unwrap();
        let program = wye_bounds::check_source(&text, None).unwrap().0;
        probes.push((text, chitin::check(program).unwrap()));
    }
    let lib = |name: &str| (name == "words").then(|| wye_syntax::Found { file: "words.wye".into(), text: WORDS.into() });
    let imports = admit_typed(IMPORTS, wye_types::check_sources(&mut wye_syntax::Sources::new("imports.wye", IMPORTS), &lib)).expect("用了模块的探针要能过");
    probes.push((IMPORTS.to_string(), imports));
    let mut refused = 0;
    for i in 0..count {
        let seed = (first + i).wrapping_mul(0x2545_f491_4f6c_dd1d);
        let (text, _) = Gen::probe(seed, &format!("made_{i}"));
        match admit(&text) {
            // 太长的不跑：解释器没开优化时一秒只有几千万步。
            Some(a) if a.steps() < 300_000 => probes.push((text, a)),
            Some(_) => {}
            None => refused += 1,
        }
    }

    // 生成、编译。
    let sources: Vec<Source> = probes.iter().map(|(_, probe)| Source { file: "x.wye", probe }).collect();
    let code = generate(&sources).unwrap();
    // 从模块引入的函数，名字里带着模块名；自己定义的不带；模块里没用到的那个不在里面。
    for name in ["fn imports__words__word<", "fn imports__words__clamp<", "fn imports__own<", "fn helpers__word<"] {
        assert!(code.contains(name), "生成的 Rust 里没有 {name}");
    }
    assert!(!code.contains("unused"));
    let mut main = String::from("mod made;\nfn go(which: usize, t: &[String]) -> String {\n    match which {\n");
    for (i, (_, a)) in probes.iter().enumerate() {
        let args: Vec<String> = (0..a.program().params.len()).map(|n| format!("&t[{n}]")).collect();
        writeln!(main, "        {i} => say(made::r#{}({})),", a.program().name, args.join(", ")).unwrap();
    }
    main += "        _ => panic!(),\n    }\n}\n";
    main += HARNESS;
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("same");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("made.rs"), code).unwrap();
    std::fs::write(dir.join("main.rs"), main).unwrap();
    let exe = dir.join(format!("same{}", std::env::consts::EXE_SUFFIX));
    // 开着溢出检查：生成的代码里要是漏了一处没带检查的算术，这里会直接崩出来。
    let built = Command::new(std::env::var("RUSTC").unwrap_or("rustc".into())).args(["--edition", "2021", "-C", "overflow-checks=on", "-D", "warnings", "-A", "dead_code", "-o"]).arg(&exe).arg(dir.join("main.rs")).output().unwrap();
    assert!(built.status.success(), "生成的 Rust 编译不过：\n{}", String::from_utf8_lossy(&built.stderr));

    // 两边各跑一遍。
    let mut rng = Rng(first.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let (mut input, mut want) = (String::new(), Vec::new());
    for (i, (source, a)) in probes.iter().enumerate() {
        for _ in 0..if i < WRITTEN.len() + 1 { 400 } else { 40 } {
            let texts: Vec<String> = a.program().params.iter().map(|max| text(&mut rng, *max as usize)).collect();
            let refs: Vec<&str> = texts.iter().map(String::as_str).collect();
            let (outcome, steps) = call_on_this_stack(a, &refs);
            assert!(steps <= a.steps(), "{source}");
            let said = match outcome {
                Ok(d) => show(&d),
                Err(Stop::InputTooLong) => "TooLong".into(),
                Err(stop) => panic!("不该停：{stop:?}\n{source}\n{texts:?}"),
            };
            want.push((i, texts.clone(), said));
            write!(input, "{i}").unwrap();
            for t in &texts {
                input += " x";
                t.bytes().for_each(|b| write!(input, "{b:02x}").unwrap());
            }
            input.push('\n');
        }
    }
    let mut child = Command::new(exe).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let feeder = std::thread::spawn(move || stdin.write_all(input.as_bytes()));
    let out = child.wait_with_output().unwrap();
    feeder.join().unwrap().unwrap();
    assert!(out.status.success(), "生成的程序崩了");
    let got = String::from_utf8(out.stdout).unwrap();
    assert_eq!(got.lines().count(), want.len());
    let mut kinds = std::collections::BTreeMap::<&str, u32>::new();
    for (got, (i, texts, want)) in got.lines().zip(&want) {
        assert_eq!(got, want, "{texts:?}\n{}", probes[*i].0);
        *kinds.entry(want.split('(').next().unwrap().trim_start_matches(|c: char| c == '-' || c.is_ascii_digit())).or_default() += 1;
    }
    println!("探针 {} 个（另有 {refused} 个被拒），比了 {} 次", probes.len(), want.len());
    assert!(kinds["TooLong"] > 0 && kinds["None"] > 0 && kinds["Some"] > 0, "{kinds:?}");
    assert!(probes.len() as u64 > count / 3, "造出来的大多没过：{}", probes.len());
}

#[test]
fn only_probes_with_usable_names_become_rust() {
    let make = |text: &str| generate(&[Source { file: "a\nb.wye", probe: &admit(text).unwrap() }]);
    assert!(make("check t() -> Finding budget steps 1 total { Finding::pass() }").unwrap_err().contains("不是探针"));
    // 名字、文件名是从外面来的：不会漏到注释外面、变成代码。
    let text = "probe t(p: Str max 1) -> Bool budget steps 1 total { p.is_empty() }";
    assert!(make(text).unwrap().contains("/// 来自 a b.wye。"));
    let mut program = wye_types::check_source(text).unwrap();
    program.contract.steps = Some(Limit { value: 99, at: Default::default() });
    program.locals[0].name = "p: &str) {} fn evil(".into();
    let odd = chitin::check(program.clone()).unwrap();
    assert!(generate(&[Source { file: "x", probe: &odd }]).unwrap().contains("pub fn t<'a>(v_0: &'a str)"));
    // 语法里这些是保留字，几丁不管这个：在写成 Rust 的时候拦住。
    for name in ["self", "super", "crate", "_"] {
        program.name = name.into();
        let odd = chitin::check(program.clone()).unwrap();
        assert!(generate(&[Source { file: "x", probe: &odd }]).unwrap_err().contains("不能叫"), "{name}");
    }
    program.name = "t() {} fn evil".into();
    assert!(chitin::check(program).is_err());
    let one = admit(text).unwrap();
    assert!(generate(&[Source { file: "x", probe: &one }, Source { file: "y", probe: &one }]).unwrap_err().contains("两个探针都叫"));
    // 探针自己定义的函数写成“探针名__函数名”，不公开；和别的名字撞上就不写。
    let with = |probe: &str, helper: &str| admit(&format!("fn {helper}(p: Str) -> Bool {{ p.is_empty() }} probe {probe}(p: Str max 1) -> Bool budget steps 1 total {{ {helper}(p) }}")).unwrap();
    let (a, b, c, d) = (with("t", "is_it"), with("t__is_it", "x"), with("t__is", "it"), with("t", "is__it"));
    let code = generate(&[Source { file: "x", probe: &a }]).unwrap();
    assert!(code.contains("\nfn t__is_it<'a>(p_1: &'a str) -> Result<bool, Refused>") && code.contains("t__is_it(p_0)?"), "{code}");
    assert!(generate(&[Source { file: "x", probe: &a }, Source { file: "y", probe: &b }]).unwrap_err().contains("两个函数都叫 t__is_it"));
    assert!(generate(&[Source { file: "x", probe: &c }, Source { file: "y", probe: &d }]).unwrap_err().contains("两个函数都叫 t__is__it"));
    assert!(generate(&[Source { file: "x", probe: &a }, Source { file: "y", probe: &c }]).is_ok());
}
