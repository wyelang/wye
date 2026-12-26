//! 机器码和解释器说的是不是一回事：同一个探针、同一段文字，两边各跑一遍，结果必须一样。
//!
//! 机器码是真的装进内存、真的让处理器执行的（`jit/mod.rs`），所以这些测试只在 x86-64 上跑。
//! 探针有手写的（每种写法都用到）、样例里的、随机造的。想多跑一些：
//! `WYE_RANDOM=20000 cargo test --release -p wye-native --test same -- --nocapture`。

#![cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]

use std::collections::BTreeMap;

use chitin::Admitted;
use chitin_run::{call_on_this_stack, Datum, Stop};
use wye_core::ir::Limit;
use wye_native::{compile, compile_typed, BROKEN, TOO_LONG};

mod jit;
use jit::Loaded;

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
    program.contract.steps = Some(Limit { value: worst.steps, at });
    program.contract.bytes = arrays.then_some(Limit { value: worst.bytes, at });
    wye_bounds::check(&program).unwrap();
    Some(chitin::check(program).unwrap_or_else(|e| panic!("前端放行了，几丁没有：{e}\n{text}")))
}

/// 手写的：每种写法至少一次。
const WRITTEN: &[&str] = &[
    // 各种字面量，包括最小的整数、要转义的文字。
    r#"probe literals(p: Str max 40) -> (Int, Int, Str, Bool, Str) budget steps 1 total { (-9223372036854775807 - 1, 9_223_372_036_854_775_807, "引号\" 反斜杠\\ 换行\n 制表\t {} $", p == "\0", "") }"#,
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
    // 除数是负数；比大小的六种写法。
    r#"probe signs(p: Str max 40, q: Str max 40) -> (Int, Int, Bool, Bool, Bool, Bool, Bool, Bool) budget steps 1 total { let (Some(a), Some(b)) = (p.parse_int(), q.parse_int()) else { return (0, 0, false, false, false, false, false, false); }; if a < -1000 || a > 1000 || b < -1000 || b >= 0 { return (1, 1, true, true, true, true, true, true); } (a / b, a % b, a < b, a <= b, a > b, a >= b, a == b, a != b) }"#,
    // 范围：空的、倒着的、从负数开始；里面套着提前离开。
    r#"probe ranges(p: Str max 40) -> Int budget steps 1 total { let mut n = 0; for i in -3..4 { if i == 2 && p.is_empty() { return n; } for _ in 0..i { n += 1; } for _ in 5..i { n += 100; } } n }"#,
    // Result、Option 套元组；`None` 和 `Err` 都要写得出类型。
    r#"probe nested(p: Str max 40) -> Result<Option<(Int, (Str, Bool))>, Option<Str>> budget steps 1 total { let Some((k, v)) = p.split_once("=") else { let r: Result<Option<(Int, (Str, Bool))>, Option<Str>> = if p.is_empty() { Err(None) } else { Err(Some(p)) }; return r; }; match v.parse_int() { Some(n) => Ok(Some((n, (k, v.contains("0"))))), None => Ok(None) } }"#,
    // 短路：右边不该看的时候不看；布尔之间的比较。
    r#"probe logic(p: Str max 40) -> (Bool, Bool, Bool, Bool) budget steps 1 total { let a = p.starts_with("a"); let b = p.ends_with("b"); (a && b || !a, a == b, a != b, p.eq_ignore_case("AbC") && !(a && !b)) }"#,
    // 自己定义的函数：函数里调用函数，在循环里提前交出值，同一个函数调用好几次，调用的参数里又是调用。
    r#"fn clamp(n: Int, top: Int) -> Int { if n < 0 { return 0; } if n > top { return top; } n } fn word(line: Str, n: Int) -> Option<Str> { let mut at = 0; for w in line.split(" ") { if w.is_empty() { continue; } if at == clamp(n, 3) { return Some(w); } at += 1; } None } probe helpers(p: Str max 60) -> (Option<Str>, Option<Str>, Int, Int) budget steps 1 total { (word(p, 0), word(p.trim(), 7), clamp(match p.parse_int() { Some(n) => n, None => -1 }, 9), clamp(clamp(5, 3), clamp(2, 9))) }"#,
    // 每一支都离开；最后没有值。
    r#"probe leaves(p: Str max 40) -> Bool budget steps 1 total { if p.is_empty() { return true; } else { match p.strip_prefix("no") { Some(_) => { return false; } None => { return p.contains("yes"); } } } }"#,
    // 数组：写出来的、收进来的；下标、个数、走一遍；收不全是 None。
    r#"probe arrays(p: Str max 80) -> (Int, Str, Int, Option<Str>) budget steps 1 total { let nums = [3, 1, 4, 1, 5]; let mut sum = 0; for n in nums { sum += n; } let Some(parts) = p.split(",").collect(max: 4) else { return (-1, "", nums.len(), None); }; let mut longest = ""; for part in parts { if part.trim().is_empty() { continue; } longest = part; } let first = if parts.len() > 0 { Some(parts[0]) } else { None }; (sum + nums[2] * 10, longest, parts.len(), first) }"#,
    // 数组的成员是元组、是 Option；按算出来的下标取。
    r#"probe tables(p: Str max 40) -> (Str, Int, Option<Int>) budget steps 1 total { let names = [("zero", 0), ("one", 1), ("two", 2)]; let maybe = [Some(7), None, Some(-1), None]; let n = match p.parse_int() { Some(n) if n >= 0 && n < 3 => n, _ => 0 }; let (name, value) = names[n]; (name, value, maybe[n + 1]) }"#,
    // 去掉两头的空白以后再切、再读成数。
    r#"probe spaces(p: Str max 80) -> (Str, Bool, Option<Int>, Int) budget steps 1 total { let t = p.trim(); let mut n = 0; for part in t.split(" ") { if part.trim().is_empty() { continue; } n += 1; } (t, t.is_empty(), t.parse_int(), n) }"#,
    // 模式里有元组套 Option、套 Result；let … else 里是多选一。
    r#"probe shapes(p: Str max 40) -> Int budget steps 1 total { let r: Result<(Int, Option<Str>), Str> = match p.split_once(":") { Some((a, b)) => match a.parse_int() { Some(n) => Ok((n, if b.is_empty() { None } else { Some(b) })), None => Err(a) }, None => Err(p) }; let (Ok((0 | 1, _)) | Err("x")) = r else { return match r { Ok((_, Some("y"))) => 5, Ok((n, None)) if n < 100 && n > -100 => n, Ok(_) => 6, Err(why) if why.is_empty() => 7, Err(_) => 8 }; }; 9 }"#,
];

/// 两段文字进去：把处理文字的那几段机器码每一种都走到。
const PAIRS: &[&str] = &[
    r#"probe pairs(p: Str max 200, q: Str max 200) -> (Bool, Bool, Bool, Bool, Option<Str>, Option<(Str, Str)>, Bool, Bool) budget steps 1 total { (p.starts_with(q), p.ends_with(q), p.contains(q), p.eq_ignore_case(q), p.strip_prefix(q), p.split_once(q), p == q, p != q) }"#,
    r#"probe pieces(p: Str max 200, q: Str max 200) -> (Option<Str>, Option<Str>, Option<Str>, Option<Str>, Int, Int, Str, Str) budget steps 1 total { let mut n = 0; let mut last = ""; for x in p.split(q) { n += 1; last = x; } let mut m = 0; let mut line = ""; for l in p.lines() { m += 1; line = l; } (p.split(q).nth(0), p.split(q).nth(1), p.split(q).nth(3), p.lines().nth(2), n, m, last, line) }"#,
    r#"probe kept(p: Str max 200, q: Str max 200) -> (Int, Option<Str>, Option<Str>, Str, Option<Int>, Option<Str>) budget steps 1 total { let (n, first, last) = match p.split(q).collect(max: 3) { Some(parts) => (parts.len(), if parts.len() > 0 { Some(parts[0]) } else { None }, if parts.len() > 2 { Some(parts[2]) } else { None }), None => (-1, None, None) }; (n, first, last, p.trim(), p.parse_int(), p.lines().nth(match q.parse_int() { Some(k) => k, None => 0 })) }"#,
];

/// 专挑难对付的文字。两两配对都试一遍。
const HARD: &[&str] = &[
    "", "a", "A", "b", "ab", "aB", "abc", "ABC", "aab", "aaab", "abab", "ababab", "ba", ",", ",,", ",,,", "a,b", "a,b,c", "a,b,c,d", ",a,", "a,,b", ":", "::", "a::b", "a:::b", " ", "  ", " a ", "\t", "\n", "\n\n", "a\n", "a\nb", "a\nb\n", "a\n\nb\n\nc", "\r", "\r\n", "a\r\nb", "a\r", "\ra",
    "a\r\n\r\nb\r\nc", "0", "7", "-0", "+0", "+", "-", "+-1", "--1", "1-", "00012", "-00012", "+5", " 5", "5 ", "1", "2", "3", "-1", "9223372036854775807", "9223372036854775808", "-9223372036854775808", "-9223372036854775809", "+9223372036854775807", "92233720368547758070", "١", "一", "二", "一二", "一,二", "é", "É",
    "\u{85}", "\u{a0}", "\u{1680}", "\u{1681}", "\u{2000}", "\u{2003}", "\u{200a}", "\u{200b}", "\u{2028}", "\u{2029}", "\u{202a}", "\u{202f}", "\u{205f}", "\u{2060}", "\u{3000}", "\u{3001}", "\u{1e80}", "\u{2080}", "\u{b}", "\u{c}", "\u{1c}", "\u{feff}", "\0", "\u{7f}", "\u{80}",
    "\u{a0}a\u{a0}", "\u{3000}一\u{3000}", " \t\u{2003}x\u{2028}\n", "\u{85}\u{85}", "a\u{1680}", "\u{205f}b", "x\u{2000}\u{200a} ", "Â", "â\u{80}", "PermitRootLogin no", "permitrootlogin NO", "=", "a=1", "k=v", "x=007", "=0", "1:", "0:y", "1:x", "7:", "@", "[", "`", "{", "Z", "z",
];

/// 随机的文字：不超过 `max` 字节，偶尔多一点点。
fn text(rng: &mut Rng, max: usize) -> String {
    let mut out = String::new();
    let want = [0, 1, 2, max / 2, max, max, max + 3][rng.below(7)];
    while out.len() < want {
        out += HARD[rng.below(HARD.len())];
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

/// 两边各跑一遍，比一比。交回这一次是哪一种结果。
fn same(source: &str, a: &Admitted, loaded: &Loaded, texts: &[&str]) -> &'static str {
    let (outcome, steps) = call_on_this_stack(a, texts);
    assert!(steps <= a.steps(), "{source}");
    let got = loaded.call(texts);
    match outcome {
        Ok(want) => {
            assert_eq!(got.as_ref(), Ok(&want), "{texts:?}\n{source}");
            match want {
                Datum::None => "None",
                Datum::Some(_) => "Some",
                Datum::Ok(_) => "Ok",
                Datum::Err(_) => "Err",
                _ => "别的",
            }
        }
        Err(Stop::InputTooLong) => {
            assert_eq!(got, Err(TOO_LONG), "{texts:?}\n{source}");
            "TooLong"
        }
        Err(stop) => panic!("不该停：{stop:?}\n{source}\n{texts:?}"),
    }
}

fn load(source: &str, a: &Admitted) -> Loaded {
    Loaded::new(compile(a).unwrap_or_else(|e| panic!("{e}\n{source}")))
}

#[test]
fn the_machine_code_and_the_interpreter_agree() {
    // 几十万次调用都在这一条线程上做，不用每次开一条。
    chitin::stack::on_own_stack(compare).unwrap();
}

fn compare() {
    let count: u64 = std::env::var("WYE_RANDOM").ok().and_then(|n| n.parse().ok()).unwrap_or(400);
    let first: u64 = std::env::var("WYE_SEED").ok().and_then(|n| n.parse().ok()).unwrap_or(1);
    let mut rng = Rng(first.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let mut kinds = BTreeMap::<&str, u64>::new();
    let mut calls = 0u64;
    let mut run = |source: &str, a: &Admitted, loaded: &Loaded, texts: &[&str]| {
        *kinds.entry(same(source, a, loaded, texts)).or_default() += 1;
        calls += 1;
    };

    // 手写的、样例里的、用了模块的：每个喂几百段随机的文字。
    let mut probes: Vec<(String, Admitted)> = WRITTEN.iter().map(|t| (t.to_string(), admit(t).unwrap_or_else(|| panic!("手写的要能过：{t}")))).collect();
    // 样例是编译的时候读进来的（这些测试还要拿到别的机器上跑）；目录还在的话，看一眼有没有漏掉新加的。
    if let Ok(dir) = std::fs::read_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/probes")) {
        assert_eq!(dir.count(), EXAMPLES.len(), "样例里的探针和这里列的不一样多");
    }
    let mut trusting = 0;
    for text in EXAMPLES {
        let text = text.to_string();
        let admitted = chitin::check(wye_bounds::check_source(&text, None).unwrap().0).unwrap();
        // 用了公理的这一版不收，要说清楚为什么。
        if let Some((_, axiom)) = admitted.program().axioms().next() {
            let why = compile(&admitted).unwrap_err();
            assert!(why.contains(&format!("用了公理 `{}`", axiom.name)) && why.contains("wye rust"), "{why}");
            trusting += 1;
            continue;
        }
        probes.push((text, admitted));
    }
    assert!(trusting >= 2 && probes.len() >= WRITTEN.len() + 3, "样例里的探针少了");
    let lib = |name: &str| (name == "words").then(|| wye_syntax::Found { file: "words.wye".into(), text: WORDS.into() });
    let imports = admit_typed(IMPORTS, wye_types::check_sources(&mut wye_syntax::Sources::new("imports.wye", IMPORTS), &lib)).expect("用了模块的探针要能过");
    probes.push((IMPORTS.to_string(), imports));
    // 栈用得最深的一次，离说好的上限还差多少字节：各个探针里最小的那个。
    let mut slack = u64::MAX;
    for (source, a) in &probes {
        let loaded = load(source, a);
        for _ in 0..400 {
            let texts: Vec<String> = a.program().params.iter().map(|max| text(&mut rng, *max as usize)).collect();
            run(source, a, &loaded, &texts.iter().map(String::as_str).collect::<Vec<_>>());
        }
        // 只有一段文字的：难对付的那些每个都试一遍。
        if a.program().params.len() == 1 {
            for t in HARD {
                run(source, a, &loaded, &[*t]);
            }
        }
        slack = slack.min(loaded.native.stack - loaded.deepest.load(std::sync::atomic::Ordering::Relaxed));
    }
    let written = probes.len();
    // 说的上限不是随便往大里说的：有探针真的用到了那么深（把一串值收进数组、分隔符不是空的那一条路）。
    assert_eq!(slack, 0, "没有一个探针把栈用到说好的那么深");

    // 两段文字的：难对付的那些两两配对。
    for source in PAIRS {
        let a = admit(source).unwrap_or_else(|| panic!("手写的要能过：{source}"));
        let loaded = load(source, &a);
        for p in HARD {
            for q in HARD {
                run(source, &a, &loaded, &[*p, *q]);
            }
        }
    }

    // 随机造的。
    let (mut made, mut refused) = (0, 0);
    for i in 0..count {
        let seed = (first + i).wrapping_mul(0x2545_f491_4f6c_dd1d);
        let (source, max) = Gen::pure_probe(seed, &format!("made_{i}"));
        let Some(a) = admit(&source) else {
            refused += 1;
            continue;
        };
        let loaded = load(&source, &a);
        made += 1;
        // 太长的不跑：解释器没开优化时一秒只有几千万步。
        if a.steps() >= 300_000 {
            continue;
        }
        for _ in 0..40 {
            let texts = max.map(|max| text(&mut rng, max));
            run(&source, &a, &loaded, &[&texts[0], &texts[1]]);
        }
    }
    println!("手写的和样例里的探针 {written} 个，配对的 {} 个，随机造的 {made} 个（另有 {refused} 个被拒）；比了 {calls} 次：{kinds:?}", PAIRS.len());
    assert!(kinds["TooLong"] > 0 && kinds["None"] > 0 && kinds["Some"] > 0 && kinds["Ok"] > 0 && kinds["Err"] > 0, "{kinds:?}");
    assert!(made > count / 3, "造出来的大多没过：{made}");
}

/// 样例里的探针。用了公理的那两个这一版不收。
const EXAMPLES: &[&str] = &[
    include_str!("../../../examples/probes/allow_line.wye"),
    include_str!("../../../examples/probes/auth_line.wye"),
    include_str!("../../../examples/probes/fstab_line.wye"),
    include_str!("../../../examples/probes/passwd_line.wye"),
    include_str!("../../../examples/probes/proxy_pass_line.wye"),
];

/// 用了模块的探针：函数写在另一个文件里，其中一个又调用了同一个模块里的另一个。
const WORDS: &str = r#"fn clamp(n: Int, top: Int) -> Int { if n < 0 { return 0; } if n > top { return top; } n }
fn word(line: Str, n: Int) -> Option<Str> { let mut at = 0; for w in line.split(" ") { if w.is_empty() { continue; } if at == clamp(n, 3) { return Some(w); } at += 1; } None }
fn unused(n: Int) -> Int { n }"#;
const IMPORTS: &str = r#"use words::{word, clamp};
probe imports(p: Str max 60) -> (Option<Str>, Option<Str>, Int) budget steps 1 total { (word(p, 0), word(p.trim(), 7), own(clamp(match p.parse_int() { Some(n) => n, None => -1 }, 9))) }
fn own(n: Int) -> Int { n + 1 }"#;

/// 几丁会拒的程序（算术可能出范围、下标可能越界），跳过几丁直接编成机器码：
/// 走到出事的那一步是停下来、没有结果，不是拿着错的数接着算，更不是读到数组外面去。
#[test]
fn what_chitin_would_refuse_stops_instead_of_going_on() {
    let load = |text: &str| {
        let program = wye_types::check_source(text).unwrap_or_else(|d| panic!("{}\n{text}", d.msg));
        Loaded::new(compile_typed(&program).unwrap())
    };
    let int = |n: i64| Ok(Datum::Int(n));
    let (min, max) = ("-9223372036854775808", "9223372036854775807");

    let sums = load("probe t(p: Str max 40, q: Str max 40) -> Int budget steps 1 total { let (Some(a), Some(b)) = (p.parse_int(), q.parse_int()) else { return 0; }; a + b }");
    assert_eq!([sums.call(&["2", "3"]), sums.call(&[max, "0"]), sums.call(&[min, "-0"]), sums.call(&[max, min])], [int(5), int(i64::MAX), int(i64::MIN), int(-1)]);
    assert_eq!([sums.call(&[max, "1"]), sums.call(&[min, "-1"]), sums.call(&["1", max])], [Err(BROKEN), Err(BROKEN), Err(BROKEN)]);
    let differences = load("probe t(p: Str max 40, q: Str max 40) -> Int budget steps 1 total { let (Some(a), Some(b)) = (p.parse_int(), q.parse_int()) else { return 0; }; a - b }");
    assert_eq!([differences.call(&["2", "3"]), differences.call(&[min, "0"]), differences.call(&["-1", min])], [int(-1), int(i64::MIN), int(i64::MAX)]);
    assert_eq!([differences.call(&[min, "1"]), differences.call(&["0", min]), differences.call(&[max, "-1"])], [Err(BROKEN), Err(BROKEN), Err(BROKEN)]);
    let products = load("probe t(p: Str max 40, q: Str max 40) -> Int budget steps 1 total { let (Some(a), Some(b)) = (p.parse_int(), q.parse_int()) else { return 0; }; a * b }");
    assert_eq!([products.call(&["-2", "3"]), products.call(&[min, "1"]), products.call(&["4611686018427387904", "-2"])], [int(-6), int(i64::MIN), int(i64::MIN)]);
    assert_eq!([products.call(&[min, "-1"]), products.call(&["4611686018427387904", "2"]), products.call(&["3037000500", "3037000500"])], [Err(BROKEN), Err(BROKEN), Err(BROKEN)]);
    let quotients = load("probe t(p: Str max 40, q: Str max 40) -> (Int, Int) budget steps 1 total { let (Some(a), Some(b)) = (p.parse_int(), q.parse_int()) else { return (0, 0); }; (a / b, a % b) }");
    let pair = |a: i64, b: i64| Ok(Datum::Tuple(vec![Datum::Int(a), Datum::Int(b)]));
    assert_eq!([quotients.call(&["-7", "2"]), quotients.call(&["7", "-2"]), quotients.call(&[min, "1"]), quotients.call(&[max, "-1"])], [pair(-3, -1), pair(-3, 1), pair(i64::MIN, 0), pair(-i64::MAX, 0)]);
    // 最小的整数除以 -1：处理器碰上这个会直接报错、进程就没了，所以机器码里是先拦住的。
    assert_eq!([quotients.call(&["1", "0"]), quotients.call(&["0", "0"]), quotients.call(&[min, "-1"])], [Err(BROKEN), Err(BROKEN), Err(BROKEN)]);
    let remainders = load("probe t(p: Str max 40, q: Str max 40) -> Int budget steps 1 total { let (Some(a), Some(b)) = (p.parse_int(), q.parse_int()) else { return 0; }; a % b }");
    assert_eq!([remainders.call(&["-7", "2"]), remainders.call(&["1", "0"]), remainders.call(&[min, "-1"])], [int(-1), Err(BROKEN), Err(BROKEN)]);
    let opposites = load("probe t(p: Str max 40) -> Int budget steps 1 total { let Some(a) = p.parse_int() else { return 0; }; -a }");
    assert_eq!([opposites.call(&[max]), opposites.call(&["-5"]), opposites.call(&[min])], [int(-i64::MAX), int(5), Err(BROKEN)]);
    // 循环里累加到装不下。
    let growing = load("probe t(p: Str max 40) -> Int budget steps 1 total { let mut n = 1; for _ in p.split(\",\") { n *= 1000000; } n }");
    assert_eq!([growing.call(&["a,b,c"]), growing.call(&["a,b,c,d"])], [int(1_000_000_000_000_000_000), Err(BROKEN)]);

    // 下标：负的、等于个数的、比类型上写的最多几个还大的，都停；在范围里的照常。
    let text = |s: &str| Ok(Datum::Str(s.into()));
    let picked = load("probe t(p: Str max 40, q: Str max 40) -> Str budget steps 1 total { let Some(parts) = p.split(\",\").collect(max: 4) else { return \"太多\"; }; let Some(i) = q.parse_int() else { return \"\"; }; parts[i] }");
    assert_eq!([picked.call(&["a,b,c", "0"]), picked.call(&["a,b,c", "2"]), picked.call(&["a,b,c,d,e", "0"]), picked.call(&["", "0"])], [text("a"), text("c"), text("太多"), text("")]);
    for i in ["3", "4", "5", "-1", "1000000", max, min, "2305843009213693952", "-2305843009213693952", "1152921504606846976"] {
        assert_eq!(picked.call(&["a,b,c", i]), Err(BROKEN), "{i}");
    }
    let written = load("probe t(p: Str max 40) -> (Int, Bool) budget steps 1 total { let all = [(1, true), (2, false), (3, true)]; let Some(i) = p.parse_int() else { return (0, false); }; all[i] }");
    let entry = |n: i64, b: bool| Ok(Datum::Tuple(vec![Datum::Int(n), Datum::Bool(b)]));
    assert_eq!([written.call(&["0"]), written.call(&["2"]), written.call(&["3"]), written.call(&["-1"]), written.call(&[max])], [entry(1, true), entry(3, true), Err(BROKEN), Err(BROKEN), Err(BROKEN)]);
}

#[test]
fn only_probes_it_can_carry_become_machine_code() {
    let refused = |text: &str| compile(&admit(text).unwrap()).unwrap_err();
    assert!(refused("check t() -> Finding budget steps 1 total { Finding::pass() }").contains("是一项检查，不是探针"));
    let why = refused("axiom fn outside_fn(n: Int) -> Int budget steps 5; probe t(p: Str max 1) -> Int budget steps 1 total { if p.is_empty() { outside_fn(1) } else { outside_fn(2) } }");
    assert!(why.contains("用了公理 `outside_fn`"), "{why}");
    // 名字要当符号名用：几丁不管名字，这里拦。
    let mut program = wye_types::check_source("probe t(p: Str max 1) -> Bool budget steps 1 total { p.is_empty() }").unwrap();
    program.name = "a b".into();
    assert!(compile_typed(&program).unwrap_err().contains("探针不能叫"));

    // 变量和算到一半的值加起来超过 1 MB 的不编：帧是开在调用的一方的栈上的。
    let big = |n: usize| {
        let mut body = String::from("let mut n = 0; ");
        for i in 0..n {
            body += &format!("let a{i} = p.split(\",\").collect(max: 256); match a{i} {{ Some(x) => {{ n += x.len(); }} None => {{}} }} ");
        }
        format!("probe t(p: Str max 40) -> Int budget steps 1 total {{ {body} n }}")
    };
    let small = compile(&admit(&big(3)).unwrap()).unwrap();
    assert!(small.frame > 3 * 514 * 8 && small.frame < 8 * 514 * 8, "{}", small.frame);
    assert_eq!(Loaded::new(small).call(&["a,b"]), Ok(Datum::Int(6)));
    assert!(refused(&big(300)).contains("超过了 1 MB"));
}

/// 结果怎么摆是写给用的人看的：照着它读 `out`。
#[test]
fn the_layout_is_spelled_out() {
    use wye_core::ty::Ty;
    let ty = Ty::option(Ty::Tuple(vec![Ty::Str, Ty::Int, Ty::result(Ty::Bool, Ty::Str)]));
    assert_eq!(wye_native::words(&ty), Ok(7));
    assert_eq!(
        wye_native::layout(&ty).unwrap(),
        "  第 0 个字：结果有没有（0 是 None，1 是 Some）\n\
         \x20 第 1 个字：结果里面的值的第 0 个成员的地址\n\
         \x20 第 2 个字：结果里面的值的第 0 个成员的字节数\n\
         \x20 第 3 个字：结果里面的值的第 1 个成员（整数）\n\
         \x20 第 4 个字：结果里面的值的第 2 个成员是哪一种（0 是 Ok，1 是 Err）\n\
         \x20 第 5 个字：结果里面的值的第 2 个成员是 Ok 时里面的值（0 是 false，1 是 true）\n\
         \x20 第 5 个字：结果里面的值的第 2 个成员是 Err 时里面的值的地址\n\
         \x20 第 6 个字：结果里面的值的第 2 个成员是 Err 时里面的值的字节数\n"
    );
    assert!(wye_native::layout(&Ty::seq(Ty::Str)).is_err() && wye_native::words(&Ty::Finding).is_err());
}

/// 真的在 Linux 上做的两件事：出来的程序自己跑，出来的 `.o` 让别人的链接器接进别的代码里。
/// 要有 GNU 的 `as`、`ld`、`readelf`。在别的系统上开发时，编成 musl 的测试程序拿到 Linux 上跑：
/// `cargo test --no-run --release --target x86_64-unknown-linux-musl -p wye-native --test same`，
/// 然后执行那个文件，带上 `--include-ignored --test-threads=1`。
#[cfg(target_os = "linux")]
mod on_linux {
    use std::os::unix::fs::PermissionsExt;
    use std::path::PathBuf;
    use std::process::{Command, Output};

    use super::*;
    use wye_native::{executable, object};

    fn scratch(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("wye-native-{}-{name}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    /// 刚写好的程序马上执行，偶尔会碰上“文件正忙”（别的线程这时候正好在开进程）：等一下再来。
    fn run(command: &mut Command) -> Output {
        for _ in 0..50 {
            match command.output() {
                Err(e) if e.kind() == std::io::ErrorKind::ExecutableFileBusy => std::thread::sleep(std::time::Duration::from_millis(20)),
                other => return other.unwrap_or_else(|e| panic!("跑不了 {command:?}：{e}")),
            }
        }
        panic!("文件一直在忙：{command:?}");
    }

    /// 那个程序印出来的样子：文字是原样的字节夹在引号中间。
    fn shown(d: &Datum, out: &mut Vec<u8>) {
        let wrapped = |open: &str, x: &Datum, out: &mut Vec<u8>| {
            out.extend_from_slice(open.as_bytes());
            shown(x, out);
            out.push(b')');
        };
        match d {
            Datum::Int(n) => out.extend_from_slice(n.to_string().as_bytes()),
            Datum::Bool(b) => out.extend_from_slice(b.to_string().as_bytes()),
            Datum::Str(s) => {
                out.push(b'"');
                out.extend_from_slice(s.as_bytes());
                out.push(b'"');
            }
            Datum::None => out.extend_from_slice(b"None"),
            Datum::Some(x) => wrapped("Some(", x, out),
            Datum::Ok(x) => wrapped("Ok(", x, out),
            Datum::Err(x) => wrapped("Err(", x, out),
            Datum::Tuple(items) => {
                out.push(b'(');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.extend_from_slice(b", ");
                    }
                    shown(item, out);
                }
                out.push(b')');
            }
        }
    }

    #[test]
    #[ignore]
    fn the_program_prints_what_the_interpreter_says() {
        chitin::stack::on_own_stack(programs).unwrap();
    }

    fn programs() {
        let dir = scratch("exe");
        let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
        let (mut runs, mut kinds) = (0, BTreeMap::<i32, u32>::new());
        for source in WRITTEN.iter().chain(PAIRS).chain(EXAMPLES) {
            let a = admit(source).unwrap();
            if a.program().axioms().next().is_some() {
                continue;
            }
            let native = compile(&a).unwrap();
            let exe = dir.join(&native.name);
            std::fs::write(&exe, executable(&native).unwrap()).unwrap();
            std::fs::set_permissions(&exe, std::fs::Permissions::from_mode(0o755)).unwrap();
            if runs == 0 {
                // 装进内存的那一段能读、能执行、不能写；栈不能执行。
                let seen = String::from_utf8(run(Command::new("readelf").arg("-lW").arg(&exe)).stdout).unwrap();
                let line = |kind: &str| seen.lines().find(|l| l.trim_start().starts_with(kind)).unwrap_or_else(|| panic!("{seen}")).to_string();
                assert!(line("LOAD").contains(" R E ") && line("GNU_STACK").contains(" RW ") && seen.contains("There are 2 program headers"), "{seen}");
            }
            let params = a.program().params.clone();
            let mut cases: Vec<Vec<String>> = (0..60).map(|_| params.iter().map(|max| text(&mut rng, *max as usize)).collect()).collect();
            if params.len() == 1 {
                cases.extend(HARD.iter().map(|t| vec![t.to_string()]));
            }
            for texts in cases {
                // 命令行上的参数里放不了零字节。
                if texts.iter().any(|t| t.contains('\0')) {
                    continue;
                }
                let (want, status) = match call_on_this_stack(&a, &texts.iter().map(String::as_str).collect::<Vec<_>>()).0 {
                    Ok(d) => {
                        let mut out = Vec::new();
                        shown(&d, &mut out);
                        out.push(b'\n');
                        (out, 0)
                    }
                    Err(Stop::InputTooLong) => (b"TooLong\n".to_vec(), 1),
                    Err(stop) => panic!("不该停：{stop:?}\n{source}"),
                };
                let got = run(Command::new(&exe).args(&texts));
                assert_eq!((String::from_utf8_lossy(&got.stdout), got.status.code()), (String::from_utf8_lossy(&want), Some(status)), "{texts:?}\n{source}");
                assert!(got.stdout == want && got.stderr.is_empty());
                *kinds.entry(status).or_default() += 1;
                runs += 1;
            }
            // 文字给得不一样多：说用法，以 64 结束。
            let got = run(Command::new(&exe).args(vec!["x"; params.len() + 1]));
            assert!(got.status.code() == Some(64) && got.stdout.is_empty() && String::from_utf8_lossy(&got.stderr).starts_with(&format!("用法：{} <文字，最长 {} 字节>", native.name, params[0])), "{got:?}");
            assert_eq!(run(&mut Command::new(&exe)).status.code(), Some(64));
        }
        // 没有结果的那一种：跳过几丁造一个会溢出的。
        let program = wye_types::check_source("probe t(p: Str max 40) -> Int budget steps 1 total { let Some(a) = p.parse_int() else { return 0; }; a + 1 }").unwrap();
        let exe = dir.join("overflows");
        std::fs::write(&exe, executable(&compile_typed(&program).unwrap()).unwrap()).unwrap();
        std::fs::set_permissions(&exe, std::fs::Permissions::from_mode(0o755)).unwrap();
        for (given, said, status) in [("-9223372036854775808", "-9223372036854775807\n", 0), ("41", "42\n", 0), ("9223372036854775807", "Broken\n", 2)] {
            let got = run(Command::new(&exe).arg(given));
            assert_eq!((String::from_utf8_lossy(&got.stdout).as_ref(), got.status.code()), (said, Some(status)));
        }
        println!("跑了 {runs} 次：{kinds:?}");
        assert!(kinds[&0] > 1000 && kinds[&1] > 0, "{kinds:?}");
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// 别人写的代码（这里是一段汇编）照着说好的调用办法去调用探针，让 GNU 的链接器把两边接起来。
    const CALLER: &str = r#"
    .intel_syntax noprefix
    .globl _start
    .text
_start:
    lea rdi, [rip + texts]
    lea rsi, [rip + out]
    call wye_passwd_line
    test rax, rax
    jne bad
    lea rbx, [rip + out]
    mov rdi, [rbx]
    imul rdi, rdi, 100
    add rdi, [rbx + 16]
    add rdi, [rbx + 24]
    add rdi, [rbx + 40]
    mov eax, 60
    syscall
bad:
    mov edi, 99
    mov eax, 60
    syscall
    .data
line:
    .ascii "root:x:7:0:root:/root:/bin/sh"
texts:
    .quad line, 29
out:
    .space 64
    .section .note.GNU-stack,"",@progbits
"#;

    #[test]
    #[ignore]
    fn the_object_file_links_into_other_code() {
        let dir = scratch("obj");
        let probes: Vec<_> = [EXAMPLES[3], EXAMPLES[2]].iter().map(|text| compile(&admit(text).unwrap()).unwrap()).collect();
        assert_eq!([probes[0].name.as_str(), probes[1].name.as_str()], ["passwd_line", "fstab_line"]);
        std::fs::write(dir.join("probes.o"), object(&probes).unwrap()).unwrap();
        std::fs::write(dir.join("caller.s"), CALLER).unwrap();
        let tool = |name: &str, args: &[&str]| {
            let out = run(Command::new(name).args(args).current_dir(&dir));
            let said = String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
            assert!(out.status.success(), "{name}：{said}");
            said
        };
        // 两个函数都在，别的文件看得见，第二个从 16 的倍数开始。
        let symbols = tool("readelf", &["-sW", "probes.o"]);
        let symbol = |name: &str| symbols.lines().find(|l| l.ends_with(name)).unwrap_or_else(|| panic!("{symbols}")).split_whitespace().map(str::to_string).collect::<Vec<_>>();
        let (first, second) = (symbol("wye_passwd_line"), symbol("wye_fstab_line"));
        assert_eq!(first[1..7], ["0000000000000000", &probes[0].code.len().to_string(), "FUNC", "GLOBAL", "DEFAULT", "1"], "{symbols}");
        assert_eq!(u64::from_str_radix(&second[1], 16).unwrap(), (probes[0].code.len() as u64).next_multiple_of(16), "{symbols}");
        assert_eq!(second[2..7], [&probes[1].code.len().to_string(), "FUNC", "GLOBAL", "DEFAULT", "1"], "{symbols}");
        // 没有要链接器填的地址：机器码自己是完整的。
        assert!(tool("readelf", &["-rW", "probes.o"]).contains("There are no relocations in this file"));
        assert_eq!(tool("as", &["--64", "caller.s", "-o", "caller.o"]), "");
        // 链接器一句话都没有（没有“栈可以执行”的警告），出来的程序算出 1 × 100 + 4 + 7 + 7。
        assert_eq!(tool("ld", &["-o", "linked", "caller.o", "probes.o"]), "");
        assert_eq!(run(&mut Command::new(dir.join("linked"))).status.code(), Some(118));
        std::fs::remove_dir_all(dir).unwrap();
    }
}
