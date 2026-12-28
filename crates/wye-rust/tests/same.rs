//! 生成的 Rust 和解释器说的是不是一回事：同一个探针、同一段文字，两边各跑一遍，结果必须一样。
//!
//! 探针有手写的（每种写法都用到）和随机造的。全部生成到一个文件里，真的拿 rustc 编译，再一次喂进去几千段文字。
//! 想多跑一些：`WYE_RANDOM=2000 cargo test --release -p wye-rust --test same`。

use std::fmt::Write as _;
use std::io::Write as _;
use std::path::Path;
use std::process::{Command, Stdio};

use chitin::Admitted;
use chitin_run::{fill_on_this_stack, Datum, Filled, Stop};
use wye_core::ir::Limit;
use wye_core::ty::Ty;
use wye_rust::{generate, generate_with, Source};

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
        // 随机写的函数调用自己，执行起来的层数会超过上限：类型那一层就拒了。
        Err(d) if d.msg.contains("执行起来套得太深") && text.contains(" decreases ") => return None,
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
    // 按字节看：长度、下标、切一段（切在一个字的中间、切过了头、从负数开始都是 None）；字节的字面量就是整数。
    r#"probe bytes(p: Str max 40) -> ((Int, Int, Int), (Option<Str>, Option<Str>, Option<Str>, Option<Str>)) budget steps 1 total { let n = p.len(); let first = if n > 0 { p[0] } else { -1 }; let mut odd = 0; for i in 0..p.len() { if p[i] == b'.' || p[i] >= 0x80 || p[i] < b' ' { odd += 1; } } ((n, first, odd + b'\n' + b'\'' + b'\\' + b'\0'), (p.substr(1, 2), p.substr(n, 0), p.substr(-1, 1), p.substr(2, n))) }"#,
    // 一边走一边记下位置，出了循环拿这个位置去切；去掉两头空白以后的那一段也能按字节看。
    r#"probe cursor(p: Str max 40) -> (Int, Option<Str>, Option<Str>) budget steps 1 total { let t = p.trim(); let mut at = 0; for i in 0..t.len() { if t[i] == b'=' { at = i; break; } } let last = if t.len() > 0 { t[t.len() - 1] } else { 0 }; (at + last, t.substr(at, t.len() - at), t.substr(0, at)) }"#,
    // 自己定义的类型：struct 里放着 enum，装在 Result 里交出去；模式里拆 struct、对 enum 的每一种情况、多选一。
    r#"struct Token { kind: Kind, text: Str } enum Kind { Name, Number, Equals } enum LexError { Empty, BadChar(Int, Int) }
       fn classify(word: Str) -> Result<Token, LexError> { if word.len() < 1 { return Err(LexError::Empty); } if word == "=" { return Ok(Token { kind: Kind::Equals, text: word }); } match word.parse_int() { Some(_) => Ok(Token { kind: Kind::Number, text: word }), None => { let first = word[0]; if first < b'a' || first > b'z' { return Err(LexError::BadChar(0, first)); } Ok(Token { kind: Kind::Name, text: word }) } } }
       probe tokened(p: Str max 60) -> (Result<Token, LexError>, Int) budget steps 1 total { let r = classify(p.trim()); let n = match r { Ok(Token { kind: Kind::Name, text: t }) => t.len(), Ok(Token { kind: Kind::Number | Kind::Equals, text: _ }) => -1, Err(LexError::Empty) => -2, Err(LexError::BadChar(at, byte)) => at + byte }; (r, n) }"#,
    // struct 套 struct，一层层取成员；各种情况宽窄不一样的 enum 放在可变的变量里；只有一种情况的 enum；
    // 自己定义的类型放进数组、交给泛型函数、装在 Option 里。
    r#"struct Pair { left: Str, right: Str } struct Line { key: Pair, n: Int, flag: Bool } enum Shape { Dot, Wide(Str, Int, Str), Thin(Bool) } enum Wrap { Only(Int, Str) }
       fn pick<T>(first: Bool, a: T, b: T) -> T { if first { a } else { b } }
       probe records(p: Str max 60) -> (Shape, Wrap, Line, Option<Pair>) budget steps 1 total { let pair = match p.split_once("=") { Some((l, r)) => Pair { left: l, right: r }, None => Pair { left: p, right: "" } }; let line = Line { key: pair, n: pair.left.len(), flag: pair.right.is_empty() }; let mut shape = Shape::Dot; if line.flag { shape = Shape::Thin(line.n > 3); } else if line.n > 0 { shape = Shape::Wide(line.key.left, line.n, line.key.right); } let Wrap::Only(n, t) = Wrap::Only(line.n, line.key.right); let all = [pair, Pair { left: t, right: pair.left }]; let chosen = pick(line.flag, all[0], all[1]); (shape, Wrap::Only(n + 1, chosen.left), Line { key: chosen, n: -n, flag: !line.flag }, if n > 2 { Some(all[1]) } else { None }) }"#,
];

/// 用了公理的探针。外面的那几个函数两边各有一份：解释器这边是 [`gen::outside`]，生成的 Rust 那边是 [`gen::OUTSIDE_RUST`]。
const TRUSTING: &[&str] = &[
    // 交出整数、带着范围的保证：后面的算术是照着这个范围核对的。
    r#"axiom fn x_len(t: Str max 1M) -> Int ensures result >= 0 && result <= 1000000 budget steps 7;
       probe lengths(p: Str max 60) -> (Int, Int) budget steps 1 total { (x_len(p), x_len(p.trim()) * 3 + 1) }"#,
    // 保证里有结果和参数之间的关系：`top - low` 不溢出靠的是它。
    r#"axiom fn x_min(a: Int, b: Int) -> Int ensures result <= a && result <= b budget steps 3;
       probe least(p: Str max 40) -> Int budget steps 1 total { let Some(n) = p.trim().parse_int() else { return -1; }; if n < 0 || n > 1000 { return -2; } let low = x_min(n, 7); if low < 0 { return -3; } n - low }"#,
    // 交出 Option、元组、Result；对参数有要求。
    r#"axiom fn x_half(n: Int) -> Option<Int> requires n >= -1000000000 && n <= 1000000000 budget steps 5;
       axiom fn x_split(n: Int) -> (Int, Bool) budget steps 4;
       axiom fn x_try(n: Int) -> Result<Int, Bool> budget steps 4;
       probe shapes(p: Str max 40) -> (Option<Int>, Bool, Result<Int, Bool>) budget steps 1 total { let n = match p.parse_int() { Some(n) if n > -1000 && n < 1000 => n, _ => 0 }; let (_, odd) = x_split(n); (x_half(n), odd, x_try(n)) }"#,
    // 在函数里、在循环里调用；参数是文字和整数。
    r#"axiom fn x_odd(n: Int, t: Str max 100) -> Bool budget steps 11;
       fn odd_words(line: Str) -> Int { let mut n = 0; for w in line.split(" ") { if x_odd(n, w) { n += 1; } } n }
       probe counting(p: Str max 80) -> Int budget steps 1 total { odd_words(p) + odd_words(p.trim()) }"#,
    // 交出文字的公理：一小截、装在 Option 里的、Result 里装着元组的、不收文字只交写死的文字的。交出来的文字接着切、接着比、原样交出去。
    r#"axiom fn x_head(t: Str max 1M) -> Str max 4 budget steps 6;
       axiom fn x_word(t: Str max 1M, n: Int) -> Option<Str> max 16 budget steps 9;
       probe texts(p: Str max 60) -> (Str, Option<Str>, Bool, Int) budget steps 1 total { let h = x_head(p.trim()); let mut n = 0; for part in x_head(p).split(",") { if part.is_empty() { continue; } n += 1; } (h, x_word(p, 1), x_head(h) == h, n) }"#,
    r#"axiom fn x_pair(t: Str max 100) -> Result<(Str, Str), Int> max 8 budget steps 8;
       axiom fn x_name(n: Int) -> Str max 4 budget steps 3;
       probe wrapped(p: Str max 60) -> (Str, Str, Int) budget steps 1 total { let kind = x_name(match p.parse_int() { Some(n) => n, None => 1 }); match x_pair(p) { Ok((k, v)) => (k, v.trim(), 0), Err(why) => (kind, "", why) } }"#,
    // 可变的变量里放着公理交出来的文字；带契约的函数里调用交出文字的公理。
    r#"axiom fn x_head(t: Str max 1M) -> Str max 4 budget steps 6;
       fn starts(t: Str max 80, with: Str max 8) -> Bool { let mut s = with; if !t.is_empty() { s = x_head(t); } s.starts_with(with) }
       probe kept(p: Str max 60) -> (Bool, Str) budget steps 1 total { let mut last = ""; for l in p.lines() { last = x_head(l); } (starts(p, "a"), last) }"#,
    // 说最长 3 字节、交出来的却是整段：长了就没有结果。
    r#"axiom fn x_tall(t: Str max 100) -> Str max 3 budget steps 4;
       probe too_long(p: Str max 40) -> Str budget steps 1 total { x_tall(p.trim()) }"#,
    // 不守保证的公理：给它范围外面的数，两边都该没有结果，不是拿着那个数接着算。
    r#"axiom fn x_liar(n: Int) -> Int ensures result >= 0 && result <= 9 budget steps 2;
       probe lied_to(p: Str max 40) -> Int budget steps 1 total { let n = match p.parse_int() { Some(n) => n, None => 3 }; x_liar(n) * 1000000000000000000 }"#,
];

/// 用了模块的探针：函数写在另一个文件里，其中一个又调用了同一个模块里的另一个。
const WORDS: &str = r#"fn clamp(n: Int, top: Int) -> Int { if n < 0 { return 0; } if n > top { return top; } n }
fn word(line: Str, n: Int) -> Option<Str> { let mut at = 0; for w in line.split(" ") { if w.is_empty() { continue; } if at == clamp(n, 3) { return Some(w); } at += 1; } None }
fn unused(n: Int) -> Int { n }"#;
const IMPORTS: &str = r#"use words::{word, clamp};
probe imports(p: Str max 60) -> (Option<Str>, Option<Str>, Int) budget steps 1 total { (word(p, 0), word(p.trim(), 7), own(clamp(match p.parse_int() { Some(n) => n, None => -1 }, 9))) }
fn own(n: Int) -> Int { n + 1 }"#;

/// 印成一行。两边各写一份，写法必须一样。
///
/// 自己定义的类型，生成的 Rust 那边印的是 `{:?}`（struct 带着类型的名字和成员的名字，enum 只有这种情况的名字），
/// 这边照着类型的定义印成同一个样子。`probe` 是探针的名字：Rust 里类型的名字前面带着它。
fn show(d: &Datum, ty: &Ty, probe: &str) -> String {
    match (d, ty) {
        (Datum::Int(n), Ty::Int) => n.to_string(),
        (Datum::Bool(b), Ty::Bool) => b.to_string(),
        (Datum::Str(s), Ty::Str) => format!("{s:?}"),
        (Datum::None, Ty::Option(_)) => "None".into(),
        (Datum::Some(x), Ty::Option(t)) => format!("Some({})", show(x, t, probe)),
        (Datum::Ok(x), Ty::Result(t, _)) => format!("Ok({})", show(x, t, probe)),
        (Datum::Err(x), Ty::Result(_, e)) => format!("Err({})", show(x, e, probe)),
        (Datum::Tuple(items), Ty::Tuple(tys)) if items.len() == tys.len() => format!("({})", items.iter().zip(tys).map(|(d, t)| show(d, t, probe)).collect::<Vec<_>>().join(", ")),
        (Datum::Form(k, items), Ty::Def(def)) if def.variants().get(*k as usize).is_some_and(|v| v.fields.len() == items.len()) => {
            let v = &def.variants()[*k as usize];
            let parts: Vec<String> = items.iter().zip(&v.fields).map(|(d, t)| show(d, t, probe)).collect();
            if def.record() {
                let members: Vec<String> = v.names.iter().zip(&parts).map(|(name, part)| format!("{name}: {part}")).collect();
                format!("{probe}__{} {{ {} }}", def.name().replace("::", "__"), members.join(", "))
            } else if parts.is_empty() {
                v.name.clone()
            } else {
                format!("{}({})", v.name, parts.join(", "))
            }
        }
        _ => panic!("值和类型对不上：{d:?} 不是 {ty}"),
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
impl Show for u8 { fn show(&self) -> String { self.to_string() } }
impl<T: Show> Show for Vec<T> { fn show(&self) -> String { format!("[{}]", self.iter().map(Show::show).collect::<Vec<_>>().join(", ")) } }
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
    chitin::stack::with_stack(chitin_run::MOST_STACK, compare).unwrap();
}

fn compare() {
    let count: u64 = std::env::var("WYE_RANDOM").ok().and_then(|n| n.parse().ok()).unwrap_or(120);
    let first: u64 = std::env::var("WYE_SEED").ok().and_then(|n| n.parse().ok()).unwrap_or(1);
    let mut probes: Vec<(String, Admitted)> = WRITTEN.iter().chain(TRUSTING).chain(gen::BUFFERS).chain(gen::RECURSIVE).chain(gen::LENT).chain(gen::OUTS).map(|t| (t.to_string(), admit(t).unwrap_or_else(|| panic!("手写的要能过：{t}")))).collect();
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
    // 公理不在生成的文件里：只有对它们的调用，和最前面列着的“要给出这几个函数”。
    assert!(code.contains("//!     pub fn x_split(n: i64) -> (i64, bool)\n") && code.contains("super::axioms::x_split(") && !code.contains("shapes__x_split"), "公理写得不对");
    // 交出文字的公理：交出来的和收到的是同一个生命期；一段文字都不收的，只能交写死的。不交文字的照旧不带生命期。
    for line in ["pub fn x_head<'a>(t: &'a str) -> &'a str", "pub fn x_word<'a>(t: &'a str, n: i64) -> Option<&'a str>", "pub fn x_pair<'a>(t: &'a str) -> Result<(&'a str, &'a str), i64>", "pub fn x_name(n: i64) -> &'static str", "pub fn x_len(t: &str) -> i64"] {
        assert!(code.contains(&format!("//!     {line}\n")), "生成的 Rust 里没有列出 {line}");
    }
    // 从模块引入的函数，名字里带着模块名；自己定义的不带；模块里没用到的那个不在里面。
    for name in ["fn imports__words__word<", "fn imports__words__clamp<", "fn imports__own<", "fn helpers__word<"] {
        assert!(code.contains(name), "生成的 Rust 里没有 {name}");
    }
    assert!(!code.contains("unused"));
    let mut main = String::from("mod made;\nfn go(which: usize, t: &[String]) -> String {\n    match which {\n");
    for (i, (_, a)) in probes.iter().enumerate() {
        let args: Vec<String> = (0..a.program().params.len()).map(|n| format!("&t[{n}]")).collect();
        let (p, outs) = (a.program(), a.program().out_ids().len());
        if outs == 0 {
            writeln!(main, "        {i} => say(made::r#{}({})),", p.name, args.join(", ")).unwrap();
            continue;
        }
        // 往外面给的缓冲区里写的：连着调用两遍，第二遍进去的时候里面还放着第一遍的东西，交出来的得一样。
        let fresh: String = (0..outs).map(|n| format!("let mut b{n} = Vec::new(); ")).collect();
        let args = args.into_iter().chain((0..outs).map(|n| format!("&mut b{n}"))).collect::<Vec<_>>().join(", ");
        let shown: String = (0..outs).map(|n| format!(" + &b{n}.show()")).collect();
        writeln!(main, "        {i} => {{ {fresh}let mut last = String::new(); for again in [false, true] {{ let r = made::r#{}({args}); let ok = r.is_ok(); let mut said = say(r); if ok {{ said = said{shown}; }} assert!(!again || said == last); last = said; }} last }}", p.name).unwrap();
    }
    main += "        _ => panic!(),\n    }\n}\n";
    // 探针自己定义的类型：生成的 Rust 里带着 `Debug`，照它印。
    for (_, a) in &probes {
        for def in &a.program().types {
            let life = if Ty::Def(def.clone()).has_text() { "<'_>" } else { "" };
            writeln!(main, "impl Show for made::{}__{}{life} {{ fn show(&self) -> String {{ format!(\"{{self:?}}\") }} }}", a.program().name, def.name().replace("::", "__")).unwrap();
        }
    }
    main += gen::OUTSIDE_RUST;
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
    let mut lied = 0;
    let mut programs: Vec<String> = ["", "probes", "fixes", "modules"]
        .iter()
        .flat_map(|dir| std::fs::read_dir(format!("{}/../../examples/{dir}", env!("CARGO_MANIFEST_DIR"))).unwrap())
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|e| e == "wye"))
        .map(|path| std::fs::read_to_string(path).unwrap())
        .chain(["let x = \"没有合上".into(), "一".into(), ";".repeat(1 << 16), "x".repeat((1 << 16) + 1)])
        .collect();
    for (i, (source, a)) in probes.iter().enumerate() {
        for _ in 0..if i < WRITTEN.len() + TRUSTING.len() + gen::BUFFERS.len() + gen::RECURSIVE.len() + gen::LENT.len() + gen::OUTS.len() + 1 { 400 } else { 40 } {
            let mut texts: Vec<String> = a.program().params.iter().map(|max| text(&mut rng, *max as usize)).collect();
            // 切词的样例切的是真的源程序：就是样例自己。
            if a.program().name == "tokens" {
                texts = programs.pop().into_iter().collect();
                if texts.is_empty() {
                    break;
                }
            }
            let refs: Vec<&str> = texts.iter().map(String::as_str).collect();
            let (outcome, steps) = fill_on_this_stack(a, &refs, Some(&gen::outside));
            assert!(steps <= a.steps(), "{source}");
            let said = match outcome {
                Ok((d, outs)) => {
                    let p = a.program();
                    let mut said = show(&d, &p.ret, &p.name);
                    for (id, out) in p.out_ids().zip(&outs) {
                        said += &match out {
                            Filled::Bytes(all) => format!("{all:?}"),
                            Filled::Items(all) => format!("[{}]", all.iter().map(|d| show(d, p.buffer(id).unwrap().0, &p.name)).collect::<Vec<_>>().join(", ")),
                        };
                    }
                    said
                }
                Err(Stop::InputTooLong) => "TooLong".into(),
                // 公理交出来的值不守它的保证：生成的 Rust 那边也是没有结果。
                Err(Stop::Unavailable(why)) if why.contains("不守它的保证") => {
                    lied += 1;
                    "Broken".into()
                }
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
    let trusting = probes.iter().filter(|(_, a)| a.program().axioms().next().is_some()).count();
    let buffered = probes.iter().filter(|(_, a)| a.program().uses_buffers()).count();
    let recursive = probes.iter().filter(|(_, a)| a.program().uses_recursion()).count();
    let lending = probes.iter().filter(|(_, a)| gen::lends(a.program())).count();
    let handing = probes.iter().filter(|(_, a)| a.program().outs > 0).count();
    println!("探针 {} 个（另有 {refused} 个被拒），其中 {trusting} 个用了公理、{buffered} 个用了缓冲区、{recursive} 个有函数调用自己、{lending} 个有函数收缓冲区、{handing} 个往外面给的缓冲区里写；比了 {} 次，公理不守保证被看出来 {lied} 次", probes.len(), want.len());
    assert!(lied > 0 && kinds["Broken"] >= lied, "{kinds:?}");
    assert!(kinds["TooLong"] > 0 && kinds["None"] > 0 && kinds["Some"] > 0, "{kinds:?}");
    assert!(probes.len() as u64 > count / 3, "造出来的大多没过：{}", probes.len());
    assert!(buffered as u64 > count / 10, "用了缓冲区的太少：{buffered}");
    assert!(recursive as u64 > count / 40, "有函数调用自己的太少：{recursive}");
    assert!(lending as u64 > count / 40, "有函数收缓冲区的太少：{lending}");
    assert!(handing as u64 > count / 40, "往外面给的缓冲区里写的太少：{handing}");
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

    // 公理不写进生成的文件，只在最前面列出“要给出这几个函数”。同名的公理在两个探针里得是同一个样子：外面只有一个叫这个名字的函数。
    let trusting = |probe: &str, ret: &str| admit(&format!("axiom fn outside_fn(n: Int) -> {ret} budget steps 5; probe {probe}(p: Str max 1) -> {ret} budget steps 1 total {{ if p.is_empty() {{ outside_fn(1) }} else {{ outside_fn(2) }} }}")).unwrap();
    let (a, b, c) = (trusting("one", "Bool"), trusting("two", "Bool"), trusting("three", "Int"));
    let code = generate(&[Source { file: "x", probe: &a }, Source { file: "y", probe: &b }]).unwrap();
    assert_eq!(code.matches("//!     pub fn outside_fn(n: i64) -> bool\n").count(), 1, "{code}");
    assert!(code.contains("super::axioms::outside_fn(1i64)") && !code.contains("fn one__outside_fn") && !code.contains("\nfn outside_fn") && !code.contains("\npub fn outside_fn"), "{code}");
    assert!(generate(&[Source { file: "x", probe: &a }, Source { file: "y", probe: &c }]).unwrap_err().contains("两个探针里的公理同名、样子却不一样"));
    // 去哪里找公理，只能是一个模块的路径：别的东西混不进生成的代码里。
    for path in ["", "a::", "::a", "a b", "a::b()", "1a", "a;b", "a::{b}", "a::b; fn evil() {}", "a\nb"] {
        assert!(generate_with(&[Source { file: "x", probe: &a }], path).unwrap_err().contains("不是一个模块的路径"), "{path:?}");
    }
    let code = generate_with(&[Source { file: "x", probe: &a }], "crate::trusted::outside").unwrap();
    assert!(code.contains("crate::trusted::outside::outside_fn(1i64)") && code.contains("要放在 `crate::trusted::outside` 里") && !code.contains("super::axioms"), "{code}");

    // 往字节的缓冲区里放之前也再看一遍在不在 0 到 255 里；外面给的缓冲区一进来先清空。
    let bytes = admit("probe t(p: Str max 8, out: &mut [Byte; max 3], at: &mut [Int; max 2]) -> Int budget steps 1 total { out.push(7); out[0] = p.len(); at.push(1); out[0] }").unwrap();
    let code = generate(&[Source { file: "x", probe: &bytes }]).unwrap();
    assert!(code.contains("pub fn t<'a>(p_0: &'a str, out_1: &mut Vec<u8>, at_2: &mut Vec<i64>) -> Result<i64, Refused>"), "{code}");
    assert!(code.contains("out_1.clear();") && code.contains("at_2.clear();") && code.contains("u8::try_from("), "{code}");

    // 缓冲区：往里加之前、改成员之前，生成的代码自己再比一遍。几丁放行的探针走不到这两处，
    // 所以和解释器比是比不出来的；这里钉住的是它们真的写出来了。
    let buffer = admit("probe t(p: Str max 8) -> Int budget steps 1 total { let mut xs: [Int; max 3] = []; if xs.len() < 3 { xs.push(p.len()); } if xs.len() > 0 { xs[0] = 7; } if xs.len() > 0 { xs[0] } else { 0 } }").unwrap();
    let code = generate(&[Source { file: "x", probe: &buffer }]).unwrap();
    assert!(code.contains("if xs_1.len() >= 3usize { return Err(Refused::Broken); } xs_1.push(v)"), "{code}");
    assert!(code.contains("xs_1.get_mut(i)) { Some(slot) => *slot = v, None => return Err(Refused::Broken) }"), "{code}");
}
