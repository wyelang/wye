//! 机器码和解释器说的是不是一回事：同一个探针、同一段文字，两边各跑一遍，结果必须一样。
//!
//! 机器码是真的装进内存、真的让处理器执行的（`jit/mod.rs`），所以这些测试只在 x86-64 上跑。
//! 探针有手写的（每种写法都用到）、样例里的、随机造的。想多跑一些：
//! `WYE_RANDOM=20000 cargo test --release -p wye-native --test same -- --nocapture`。
//!
//! 用了公理的探针，外面的那几个函数两边给的是同一份（[`outside`]）：解释器直接调用它；
//! 机器码那边经过 `jit/mod.rs` 里的一小段，照机器码那一层的约定把参数读出来、把结果摆回去。

#![cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]

use std::collections::BTreeMap;

use chitin::Admitted;
use chitin_run::{call_with_on_this_stack, fill_on_this_stack, Datum, Filled, Stop};
use wye_core::ir::{ExprKind, Limit};
use wye_native::{compile, compile_typed, BROKEN, TOO_LONG};

mod jit;
use jit::{Loaded, Outsider};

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
    // 赋值的右边念到的正是被赋值的那个变量：先算完，再搬过去。
    r#"struct Pair { left: Str, right: Str } probe swapped(p: Str max 40) -> (Pair, Int) budget steps 1 total { let mut pair = match p.split_once("=") { Some((l, r)) => Pair { left: l, right: r }, None => Pair { left: p, right: "" } }; pair = Pair { left: pair.right, right: pair.left }; let mut n = p.len(); n = n - n / 2; (pair, n) }"#,
    // 调用的参数里又调用同一个函数：各个参数都算完了才放进去，先算的不会被后算的那一次调用冲掉。
    r#"fn less(a: Int, b: Int) -> Int { a - b } probe nested_calls(p: Str max 40) -> (Int, Int) budget steps 1 total { let n = p.len(); (less(less(n, 3), less(2, n)), less(less(less(n, 1), less(n, 2)), less(1, less(n, n)))) }"#,
    // 按 `\r` 切开以后再按行走：换行正好在一段的头一个字节上，它前面（已经不是这一段的）是 `\r`。
    r#"probe inner_lines(p: Str max 80) -> (Int, Int, Str) budget steps 1 total { let mut n = 0; let mut bytes = 0; let mut last = ""; for part in p.split("\r") { for line in part.lines() { n += 1; bytes += line.len(); last = line; } } (n, bytes, last) }"#,
];

/// 用了公理的探针。外面的那几个函数见 [`outside`]。
const TRUSTING: &[&str] = &[
    // 交出整数、带着范围的保证：后面的算术是照着这个范围核对的。
    r#"axiom fn x_len(t: Str max 1M) -> Int ensures result >= 0 && result <= 1000000 budget steps 7;
       probe lengths(p: Str max 60) -> (Int, Int) budget steps 1 total { (x_len(p), x_len(p.trim()) * 3 + 1) }"#,
    // 保证里有结果和参数之间的关系：`n - low` 不溢出靠的是它。
    r#"axiom fn x_min(a: Int, b: Int) -> Int ensures result <= a && result <= b budget steps 3;
       probe least(p: Str max 40) -> Int budget steps 1 total { let Some(n) = p.trim().parse_int() else { return -1; }; if n < 0 || n > 1000 { return -2; } let low = x_min(n, 7); if low < 0 { return -3; } n - low }"#,
    // 交出 Option、元组、Result；对参数有要求。
    r#"axiom fn x_half(n: Int) -> Option<Int> requires n >= -1000000000 && n <= 1000000000 budget steps 5;
       axiom fn x_split(n: Int) -> (Int, Bool) budget steps 4;
       axiom fn x_try(n: Int) -> Result<Int, Bool> budget steps 4;
       probe shapes(p: Str max 40) -> (Option<Int>, Bool, Result<Int, Bool>) budget steps 1 total { let n = match p.parse_int() { Some(n) if n > -1000 && n < 1000 => n, _ => 0 }; let (_, odd) = x_split(n); (x_half(n), odd, x_try(n)) }"#,
    // 在函数里、在循环里调用；参数是文字和整数；调用的参数里又是调用。
    r#"axiom fn x_odd(n: Int, t: Str max 100) -> Bool budget steps 11;
       axiom fn x_min(a: Int, b: Int) -> Int ensures result <= a && result <= b budget steps 3;
       fn odd_words(line: Str) -> Int { let mut n = 0; for w in line.split(" ") { if x_odd(n, w) { n += 1; } } n }
       fn deeper(line: Str) -> Int { odd_words(line) + odd_words(line.trim()) }
       probe counting(p: Str max 80) -> Int budget steps 1 total { x_min(x_min(deeper(p), 50), x_min(9, odd_words(p))) }"#,
    // 交出文字的公理：一小截、装在 Option 里的、Result 里装着元组的。交出来的文字接着切、接着比、再交给公理、原样交出去。
    r#"axiom fn x_head(t: Str max 1M) -> Str max 4 budget steps 6;
       axiom fn x_word(t: Str max 1M, n: Int) -> Option<Str> max 16 budget steps 9;
       probe texts(p: Str max 60) -> (Str, Option<Str>, Bool, Int) budget steps 1 total { let h = x_head(p.trim()); let mut n = 0; for part in x_head(p).split(",") { if part.is_empty() { continue; } n += 1; } (h, x_word(p, 1), x_head(h) == h, n) }"#,
    r#"axiom fn x_pair(t: Str max 100) -> Result<(Str, Str), Int> max 8 budget steps 8;
       probe wrapped(p: Str max 60) -> (Str, Str, Int) budget steps 1 total { match x_pair(p) { Ok((k, v)) => (k, v.trim(), 0), Err(why) => ("", "", why) } }"#,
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
    // 保证里带着常数、结果的系数不是 1：照解释器的算法一项一项加。
    r#"axiom fn n_near(a: Int) -> Int ensures result <= a + 5 && result >= a - 5 budget steps 3;
       axiom fn n_twice(a: Int) -> Int ensures 2 * result + a >= 0 budget steps 3;
       probe relations(p: Str max 40) -> (Int, Int) budget steps 1 total { let Some(a) = p.trim().parse_int() else { return (0, 0); }; (n_near(a), n_twice(a)) }"#,
    // 参数里套着的文字：在 Option 里、在元组里、在 Result 里。交出来的是其中一段，哪一段在要到跑的时候才知道。
    r#"axiom fn n_first(which: Option<Str> max 40, pair: (Int, Str) max 40, r: Result<Str, Int> max 40) -> Str max 40 budget steps 9;
       probe nested_texts(p: Str max 40, q: Str max 40) -> (Str, Str) budget steps 1 total { let which = if p.starts_with("a") { Some(p) } else { None }; let r: Result<Str, Int> = if q.is_empty() { Err(7) } else { Ok(q.trim()) }; (n_first(which, (1, "写在程序里的"), r), n_first(None, (2, p), Err(0))) }"#,
    // 保证的两头正好踩到：交出来的数等于上限、等于下限都算守住了，多一个才不算。
    r#"axiom fn n_top(a: Int) -> Int ensures result >= -3 && result <= 3 budget steps 3;
       probe edges(p: Str max 40) -> (Int, Int) budget steps 1 total { let n = match p.parse_int() { Some(n) if n >= -9 && n <= 9 => n, _ => 3 }; (n_top(n), n_top(0 - n)) }"#,
];

/// 保证里的关系要用两个字宽的数来算的：一个字宽算，最小的整数减最小的整数会绕回来，看上去像是守住了。
/// 第二个连两个字宽都装不下（三个最大的整数各乘上最大的整数）：那就是没守住。
const WIDE: &[&str] = &[
    r#"axiom fn n_wide(a: Int, b: Int) -> Int ensures result <= a + b budget steps 3;
       probe wide(p: Str max 40, q: Str max 40) -> Int budget steps 1 total { let (Some(a), Some(b)) = (p.parse_int(), q.parse_int()) else { return 0; }; n_wide(a, b) }"#,
    r#"axiom fn n_huge(a: Int, b: Int) -> Int ensures 9223372036854775807 * result + 9223372036854775807 * a + 9223372036854775807 * b <= 0 budget steps 3;
       probe huge(p: Str max 40, q: Str max 40) -> Int budget steps 1 total { let (Some(a), Some(b)) = (p.parse_int(), q.parse_int()) else { return 0; }; n_huge(a, b) }"#,
];

/// 外面的那几个函数。随机造的探针和样例用的在 [`gen::outside`] 里，这里多两个。
fn outside(name: &str, args: &[Datum]) -> Option<Datum> {
    Some(match (name, args) {
        // 三个参数里头一段在的文字。
        ("n_first", [which, Datum::Tuple(pair), r]) => match (which, pair.as_slice(), r) {
            (Datum::Some(t), _, _) | (Datum::None, _, Datum::Ok(t)) => (**t).clone(),
            (Datum::None, [_, t], Datum::Err(_)) => t.clone(),
            _ => return None,
        },
        // 交出第一个数：`b` 不是负的才守得住 `result <= a + b`。
        ("n_wide", [Datum::Int(a), Datum::Int(_)]) => Datum::Int(*a),
        // 两个都是最大的整数时交出最大的整数：三项加起来，两个字宽也装不下。别的时候交 0：`a + b` 不是正的才守得住。
        ("n_huge", [Datum::Int(a), Datum::Int(b)]) => Datum::Int(if *a == i64::MAX && *b == i64::MAX { i64::MAX } else { 0 }),
        // 离 `a` 不远，有时候远了一步。
        ("n_near", [Datum::Int(a)]) => Datum::Int(a.wrapping_add(a.wrapping_add(6).rem_euclid(13) - 6)),
        // `a` 的一半的相反数；`a` 是 0 的时候交出最小的整数——乘上 -2 正好是高的那个字里的 1。
        ("n_twice", [Datum::Int(a)]) => Datum::Int(if *a == 0 { i64::MIN } else { -(a / 2) }),
        // 保证的是 -3 到 3；交出来的最远到 ±4：正好踩在两头上的算守住了，多一个才不算。
        ("n_top", [Datum::Int(a)]) => Datum::Int((*a).clamp(-4, 4)),
        _ => return gen::outside(name, args),
    })
}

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
    // 和某一种空白只差一个字节的字：头一个字节、最后一个字节一样，中间不一样；四个字节的字，后三个字节看着像一个空白。
    "\u{211f}", "\u{211f}a\u{211f}", "\u{3040}", "a\u{3040}", "\u{3040}a", "\u{10000}", "a\u{10000}", "\u{10000}a", "\u{1040}", "a\u{1a80}", "\u{20a8}", "a\u{205e}", "a\u{3080}", "\u{2e80}", "a\u{a080}", "a\u{1f680}",
];

/// 样例里的探针读的那几种行：光靠上面那些凑不出来，外面的函数就一次也调用不到。
const LINES: &[&str] = &[
    "allow 203.0.113.0/24;", "allow all;", "allow 203.0.113.7;", "  allow 203.0.113.0/99 ;", "allow ;", "allow /8;", "deny all;",
    "proxy_pass http://blue:8080/;", "proxy_pass http://user@[2001:db8::1]:80/x;", "proxy_pass http://localhost/;", "proxy_pass http://LocalHost:81;", "proxy_pass nothing;", "proxy_pass http://;", "proxy_pass https://一二.example/路径?x#y;",
    // 连着写了两遍的词：同一行里的、跨了行的、隔着好几个空格的。
    "paris in the the spring", "行尾的 的\n的 行首", "a  a", "a b a b", "1,2,3,4,5,6,7,8,9", "k=v;k2=v2;bare;a=b;c=d", "一 2 三 4 五 6 七",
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
    let (outcome, steps) = fill_on_this_stack(a, texts, Some(&outside));
    assert!(steps <= a.steps(), "{source}");
    // 每段文字贴着后面那页碰不得的内存放一遍，贴着前面的再放一遍：结果得一样，而且哪一头多读一个字节都过不去。
    let got = loaded.fill(texts);
    assert_eq!(loaded.fill_at(texts, true), got, "文字换个地方放，结果就不一样了：{texts:?}\n{source}");
    match outcome {
        Ok(want) => {
            assert_eq!(got.as_ref(), Ok(&want), "{texts:?}\n{source}");
            match want.0 {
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
        // 公理交出来的值不守它的保证：机器码那边也是没有结果。
        Err(Stop::Unavailable(why)) if why.contains("不守它的保证") => {
            assert_eq!(got, Err(BROKEN), "{texts:?}\n{source}");
            "Lied"
        }
        Err(stop) => panic!("不该停：{stop:?}\n{source}\n{texts:?}"),
    }
}

fn load(source: &str, a: &Admitted) -> Loaded {
    Loaded::with(compile(a).unwrap_or_else(|e| panic!("{e}\n{source}")), |_| Outsider::Data(outside))
}

#[test]
fn the_machine_code_and_the_interpreter_agree() {
    // 几十万次调用都在这一条线程上做，不用每次开一条。栈照最深的探针留：调用自己的函数在解释器里是一层套一层走进去的。
    chitin::stack::with_stack(chitin_run::MOST_STACK, compare).unwrap();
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
    let mut probes: Vec<(String, Admitted)> = WRITTEN.iter().chain(TRUSTING).chain(gen::BUFFERS).chain(gen::RECURSIVE).chain(gen::LENT).chain(gen::OUTS).map(|t| (t.to_string(), admit(t).unwrap_or_else(|| panic!("手写的要能过：{t}")))).collect();
    // 样例是编译的时候读进来的（这些测试还要拿到别的机器上跑）；目录还在的话，看一眼有没有漏掉新加的。
    if let Ok(dir) = std::fs::read_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/probes")) {
        assert_eq!(dir.count(), EXAMPLES.len(), "样例里的探针和这里列的不一样多");
    }
    for text in EXAMPLES {
        let text = text.to_string();
        let admitted = chitin::check(wye_bounds::check_source(&text, None).unwrap().0).unwrap();
        probes.push((text, admitted));
    }
    assert!(probes.iter().filter(|(_, a)| a.program().axioms().next().is_some()).count() >= TRUSTING.len() + 2, "样例里用了公理的探针少了");
    let lib = |name: &str| (name == "words").then(|| wye_syntax::Found { file: "words.wye".into(), text: WORDS.into() });
    let imports = admit_typed(IMPORTS, wye_types::check_sources(&mut wye_syntax::Sources::new("imports.wye", IMPORTS), &lib)).expect("用了模块的探针要能过");
    probes.push((IMPORTS.to_string(), imports));
    // 栈用得最深的一次，离说好的上限还差多少字节：各个探针里最小的那个。
    let mut slack = u64::MAX;
    let mut asked = 0;
    for (source, a) in &probes {
        let loaded = load(source, a);
        for _ in 0..400 {
            let texts: Vec<String> = a.program().params.iter().map(|max| text(&mut rng, *max as usize)).collect();
            run(source, a, &loaded, &texts.iter().map(String::as_str).collect::<Vec<_>>());
        }
        // 只有一段文字的：难对付的那些每个都试一遍。
        if a.program().params.len() == 1 {
            for t in HARD.iter().chain(LINES) {
                run(source, a, &loaded, &[*t]);
            }
        }
        slack = slack.min(loaded.native.stack - loaded.deepest.load(std::sync::atomic::Ordering::Relaxed));
        // 用了公理的，外面的函数真的被调用到了。
        assert_eq!(loaded.outside_calls() > 0, a.program().axioms().next().is_some(), "{source}");
        asked += loaded.outside_calls();
    }
    let written = probes.len();
    // 说的上限不是随便往大里说的：有探针真的用到了那么深（把一串值收进数组、分隔符不是空的那一条路）。
    assert_eq!(slack, 0, "没有一个探针把栈用到说好的那么深");

    // 两段文字的：难对付的那些两两配对。
    for source in PAIRS.iter().chain(WIDE) {
        let a = admit(source).unwrap_or_else(|| panic!("手写的要能过：{source}"));
        let loaded = load(source, &a);
        for p in HARD {
            for q in HARD {
                run(source, &a, &loaded, &[*p, *q]);
            }
        }
        asked += loaded.outside_calls();
    }

    // 随机造的：一半不用公理，一半可以用（造出来真用了的才算）。
    let (mut made, mut trusting, mut refused, mut buffered, mut recursive, mut lending, mut handing) = (0, 0, 0, 0, 0, 0, 0);
    // 阶段三加的五样（按字节看文字、自己定义的类型、缓冲区、调用自己的函数、借缓冲区或者往外写）：各有多少个探针用了，
    // 一个探针里同时用了几样的各有多少个。
    let (mut five_each, mut together) = ([0u64; 5], [0u64; 6]);
    for i in 0..2 * count {
        let seed = (first + i / 2).wrapping_mul(0x2545_f491_4f6c_dd1d);
        let (source, max) = if i % 2 == 0 { Gen::pure_probe(seed, &format!("made_{}", i / 2)) } else { Gen::probe(seed ^ 0x5851_f42d_4c95_7f2d, &format!("trusting_{}", i / 2)) };
        if i % 2 == 1 && !gen::AXIOMS.iter().any(|(name, _)| source.contains(&format!("{name}("))) {
            continue;
        }
        let Some(a) = admit(&source) else {
            refused += 1;
            continue;
        };
        let loaded = load(&source, &a);
        if i % 2 == 0 {
            made += 1;
        } else {
            trusting += 1;
        }
        buffered += u64::from(a.program().uses_buffers());
        recursive += u64::from(a.program().uses_recursion());
        lending += u64::from(gen::lends(a.program()));
        handing += u64::from(a.program().outs > 0);
        // 太长的不跑：解释器没开优化时一秒只有几千万步。
        if a.steps() >= 300_000 {
            continue;
        }
        // 下面数的只是真的跑了、比了的。
        let five = [a.program().uses_bytes(), a.program().uses_types(), a.program().uses_buffers(), a.program().uses_recursion(), gen::lends(a.program()) || a.program().outs > 0];
        for (n, used) in five_each.iter_mut().zip(five) {
            *n += u64::from(used);
        }
        together[five.iter().filter(|used| **used).count()] += 1;
        for _ in 0..40 {
            let texts = max.map(|max| text(&mut rng, max));
            run(&source, &a, &loaded, &[&texts[0], &texts[1]]);
        }
        asked += loaded.outside_calls();
    }
    println!(
        "手写的和样例里的探针 {written} 个，配对的 {} 个，随机造的 {made} 个、用了公理的 {trusting} 个、这两样里用了缓冲区的 {buffered} 个、有函数调用自己的 {recursive} 个、有函数收缓冲区的 {lending} 个、往外面给的缓冲区里写的 {handing} 个（另有 {refused} 个被拒）；比了 {calls} 次，当中调用外面的函数 {asked} 次：{kinds:?}",
        PAIRS.len() + WIDE.len()
    );
    let [by_byte, typed, holding, calling, passing] = five_each;
    println!("随机造的里面真的跑了的 {} 个。阶段三的五样：按字节看文字的 {by_byte} 个、自己定义了类型的 {typed} 个、用了缓冲区的 {holding} 个、有函数调用自己的 {calling} 个、借缓冲区或者往外写的 {passing} 个；一个探针里用了 0 到 5 样的各有 {together:?} 个", together.iter().sum::<u64>());
    assert!(kinds["TooLong"] > 0 && kinds["None"] > 0 && kinds["Some"] > 0 && kinds["Ok"] > 0 && kinds["Err"] > 0 && kinds["Lied"] > 0, "{kinds:?}");
    assert!(made > count / 3, "造出来的大多没过：{made}");
    assert!(count < 100 || trusting > count / 20, "用了公理的太少：{trusting}");
    assert!(count < 100 || buffered > count / 10, "用了缓冲区的太少：{buffered}");
    assert!(count < 100 || recursive > count / 40, "有函数调用自己的太少：{recursive}");
    assert!(count < 100 || lending > count / 40, "有函数收缓冲区的太少：{lending}");
    assert!(count < 100 || handing > count / 40, "往外面给的缓冲区里写的太少：{handing}");
    // 五样里每一样都有不少探针真的跑了；几样一起用的也有，五样都用的也有。
    assert!(count < 100 || five_each.iter().all(|n| *n > count / 50), "五样里有一样跑得太少：{five_each:?}");
    assert!(count < 100 || together[3] + together[4] + together[5] > count / 20, "几样一起用的太少：{together:?}");
    assert!(count < 1000 || together[5] > 0, "没有一个探针五样都用：{together:?}");
}

/// 样例里的探针。
const EXAMPLES: &[&str] = &[
    include_str!("../../../examples/probes/allow_line.wye"),
    include_str!("../../../examples/probes/auth_line.wye"),
    include_str!("../../../examples/probes/fstab_line.wye"),
    include_str!("../../../examples/probes/passwd_line.wye"),
    include_str!("../../../examples/probes/proxy_pass_line.wye"),
    include_str!("../../../examples/probes/quoted_line.wye"),
    // 后面只在 Linux 上跑的那几条是按位置取前面几个的：新的样例接在最后。
    include_str!("../../../examples/probes/next_token.wye"),
    include_str!("../../../examples/probes/token_or_error.wye"),
    include_str!("../../../examples/probes/doubled_word.wye"),
    include_str!("../../../examples/probes/outline.wye"),
    include_str!("../../../examples/probes/calc.wye"),
    include_str!("../../../examples/probes/tokens.wye"),
];

/// 调用自己的函数（S25）。算式子的那个样例：随机造的式子、一层套一层的括号，两边算出来的一样；
/// 栈最多用多少是照“最多同时跑几层”算的，每一次调用都量过没有超（量的办法在 `jit` 里）。
#[test]
fn a_function_that_calls_itself_runs_the_same_in_machine_code() {
    chitin::stack::with_stack(chitin_run::MOST_STACK, formulas).unwrap();
}

/// 往外面给的缓冲区里写（S26）。切词的那个样例：把所有样例的源程序、把它们截断的、改坏一个字节的各切一遍，
/// 两边给出的结果一样、写出去的字节一个不差。
#[test]
fn a_program_cut_into_words_comes_out_as_the_same_bytes() {
    chitin::stack::with_stack(chitin_run::MOST_STACK, words_of_programs).unwrap();
}

fn words_of_programs() {
    let source = *EXAMPLES.iter().find(|text| text.contains("probe tokens(")).expect("切词的样例");
    let a = chitin::check(wye_bounds::check_source(source, None).unwrap().0).unwrap();
    let loaded = load(source, &a);
    let mut rng = Rng(0x26_5eed);
    let (mut kinds, mut written, mut all) = (BTreeMap::<String, u64>::new(), 0, String::new());
    let mut run = |text: &str| {
        let kind = same(source, &a, &loaded, &[text]);
        if let Ok((_, outs)) = loaded.fill(&[text]) {
            let [Filled::Bytes(out)] = &outs[..] else { panic!("{outs:?}") };
            written += out.len();
        }
        *kinds.entry(kind.to_string()).or_default() += 1;
    };
    let mut texts: Vec<String> = EXAMPLES.iter().map(|text| text.to_string()).collect();
    for dir in ["", "fixes", "modules"] {
        // 编好的测试拿到别的机器上跑的时候，那里没有这些文件：只用上面编在里面的。
        let Ok(entries) = std::fs::read_dir(format!("{}/../../examples/{dir}", env!("CARGO_MANIFEST_DIR"))) else { continue };
        let mut paths: Vec<_> = entries.map(|entry| entry.unwrap().path()).filter(|path| path.extension().is_some_and(|e| e == "wye")).collect();
        paths.sort();
        texts.extend(paths.iter().map(|path| std::fs::read_to_string(path).unwrap()));
    }
    for text in &texts {
        run(text);
        for _ in 0..6 {
            let cut = (0..=rng.below(text.len())).rev().find(|n| text.is_char_boundary(*n)).unwrap();
            run(&text[..cut]);
            run(&format!("{}{}{}", &text[..cut], ["\"", "\\", "一", "\0", "//", "\x7f", "9"][rng.below(7)], &text[cut..]));
        }
        all += text;
    }
    run(&";".repeat(1 << 16));
    run(&"a ".repeat(1 << 15));
    let long = all.repeat(1 + (1 << 16) / all.len());
    run(&long[..(0..=1 << 16).rev().find(|n| long.is_char_boundary(*n)).unwrap()]);
    run(&"x".repeat((1 << 16) + 1));
    println!("切词：{kinds:?}，一共写出 {written} 个字节；栈最多 {} 字节，机器码 {} 字节", loaded.native.stack, loaded.native.code.len());
    assert!(kinds["Ok"] > 100 && kinds["Err"] > 20 && kinds["TooLong"] > 0 && written > 500_000, "{kinds:?} {written}");
}

/// 随机造一个式子，多半是对的。
fn formula(rng: &mut Rng, depth: usize, out: &mut String) {
    if rng.chance(20) {
        out.push(' ');
    }
    match rng.below(if depth == 0 { 2 } else { 7 }) {
        0 | 1 => *out += &[0usize, 1, 2, 7, 10, 999, 1000, 1_000_000, 1_000_001][rng.below(9)].to_string(),
        2 | 3 => {
            out.push('(');
            formula(rng, depth - 1, out);
            out.push(')');
        }
        _ => {
            formula(rng, depth - 1, out);
            out.push(['+', '-', '*', '/'][rng.below(4)]);
            formula(rng, depth - 1, out);
        }
    }
    if rng.chance(2) {
        *out += [" ", ")", "(", "x", "+", " 1"][rng.below(6)];
    }
}

fn formulas() {
    let source = *EXAMPLES.iter().find(|text| text.contains("probe calc(")).expect("算式子的样例");
    let a = chitin::check(wye_bounds::check_source(source, None).unwrap().0).unwrap();
    let loaded = load(source, &a);
    let count: usize = std::env::var("WYE_RANDOM").ok().and_then(|n| n.parse().ok()).unwrap_or(400);
    let mut rng = Rng(0x25_5eed);
    let mut kinds = BTreeMap::<String, u64>::new();
    let mut most = 0;
    let mut run = |line: &str| {
        let (outcome, steps) = call_with_on_this_stack(&a, &[line], &outside);
        assert!(steps <= a.steps(), "{line}");
        most = most.max(steps);
        let got = loaded.call(&[line]);
        let kind = match outcome {
            Ok(want) => {
                assert_eq!(got.as_ref(), Ok(&want), "{line}");
                match want {
                    Datum::Ok(_) => "Ok".to_string(),
                    Datum::Err(e) => match *e {
                        Datum::Form(k, _) => ["Bad", "TooDeep", "TooLong", "TooBig", "DivByZero"][k as usize].to_string(),
                        other => panic!("{line}：{other:?}"),
                    },
                    other => panic!("{line}：{other:?}"),
                }
            }
            Err(Stop::InputTooLong) => {
                assert_eq!(got, Err(TOO_LONG), "{line}");
                "太长".to_string()
            }
            Err(stop) => panic!("不该停：{stop:?}\n{line}"),
        };
        *kinds.entry(kind).or_default() += 1;
    };
    for _ in 0..40 * count {
        let (mut line, depth) = (String::new(), rng.below(7));
        formula(&mut rng, depth, &mut line);
        run(&line);
    }
    // 一层套一层：光是括号；括号里还带着加法（每层调用自己两回）。从没有到比写明的深度还深。
    for n in 0..70 {
        run(&format!("{}1{}", "(".repeat(n), ")".repeat(n)));
        run(&format!("{}1{}", "(2*".repeat(n), ")".repeat(n)));
        run(&format!("{}1{}", "1+(".repeat(n), ")".repeat(n)));
    }
    let deepest = loaded.deepest.load(std::sync::atomic::Ordering::Relaxed);
    println!("算式子：{kinds:?}；最多 {most} 步（最坏 {}）；栈最深用了 {deepest} 字节，说好的上限 {}，帧 {}", a.steps(), loaded.native.stack, loaded.native.frame);
    for kind in ["Ok", "Bad", "TooDeep", "TooBig", "DivByZero", "太长"] {
        assert!(kinds.get(kind).is_some_and(|n| *n > 0), "{kind}：{kinds:?}");
    }
    // 套到最深的时候，栈用到了帧以外很远的地方：压在栈上的那些东西是真的压了。
    assert!(deepest > loaded.native.frame + 8 * 64, "{deepest}");

    // 一条道走到底、最里面把一串值收进数组的那一个：说好的上限正好用完，一个字节不多。
    let source = *gen::RECURSIVE.iter().find(|text| text.contains("probe deep(")).expect("走到底的那一个");
    let a = admit(source).unwrap();
    let loaded = load(source, &a);
    for line in ["", "a", "a,b", "a,b,c,d", "a,b,c,d,e", ",,,"] {
        assert_eq!(same(source, &a, &loaded, &[line]), "别的", "{line}");
    }
    assert_eq!(loaded.deepest.load(std::sync::atomic::Ordering::Relaxed), loaded.native.stack, "栈没有正好用到说好的那么深");
}

/// 用了模块的探针：函数写在另一个文件里，其中一个又调用了同一个模块里的另一个。
const WORDS: &str = r#"fn clamp(n: Int, top: Int) -> Int { if n < 0 { return 0; } if n > top { return top; } n }
fn word(line: Str, n: Int) -> Option<Str> { let mut at = 0; for w in line.split(" ") { if w.is_empty() { continue; } if at == clamp(n, 3) { return Some(w); } at += 1; } None }
fn unused(n: Int) -> Int { n }"#;
const IMPORTS: &str = r#"use words::{word, clamp};
probe imports(p: Str max 60) -> (Option<Str>, Option<Str>, Int) budget steps 1 total { (word(p, 0), word(p.trim(), 7), own(clamp(match p.parse_int() { Some(n) => n, None => -1 }, 9))) }
fn own(n: Int) -> Int { n + 1 }"#;

/// 要的栈比系统给主线程的那一块还多的三个探针（S27）。头一个帧就有 48 MB：六个最多一百万个整数的缓冲区。
const WIDE_FRAME: &str = "probe wide(p: Str max 40) -> (Int, Int, Int) budget steps 1 total { let mut a: [Int; max 1M] = []; let mut b: [Int; max 1M] = []; let mut c: [Int; max 1M] = []; let mut d: [Int; max 1M] = []; let mut e: [Int; max 1M] = []; let mut f: [Int; max 1M] = []; a.push(p.len()); for i in 0..p.len() { if f.len() < 1000000 { f.push(p[i]); } } (a.len() + b.len() + c.len() + d.len() + e.len(), f.len(), if f.len() > 0 { f[0] } else { -1 }) }";
/// 第二个帧不大，调用自己的函数每一层有一个 128 KB 的缓冲区：四十一层压下去是 5 MB 多。
const DEEP_STACK: &str = "fn down(n: Int, depth: Int) -> Int requires n >= 0 && n <= 100 && depth >= 0 && depth <= 40 decreases depth calls 41 else -1 { let mut xs: [Int; max 16384] = []; xs.push(n); if depth <= 0 || n >= 100 { return xs.len(); } let below = down(n + 1, depth - 1); if below < 0 || below > 1000 { return -1; } below + xs.len() }
probe deep_down(p: Str max 40) -> Int budget steps 1 total { down(p.len(), 40) }";
/// 第三个是从标准输入读、往标准输出写的那一种。
const WIDE_FILTER: &str = "probe wide_filter(p: Str max 64K, out: &mut [Byte; max 64K]) -> Int budget steps 1 total { let mut keep: [Int; max 1M] = []; for i in 0..p.len() { if keep.len() < 1000000 { if out.len() < 65536 { keep.push(p[i]); out.push(p[i]); } } } keep.len() }";

/// 第四个往外写、缓冲区印在结果后面：栈上放结果、放成员的地方正好是 16 的整数倍，栈顶差一个字、少留一个成员的地方都会写到那一段外面去。
const WIDE_ROWS: &str = "probe wide_rows(p: Str max 40, rows: &mut [(Str, Int, Str); max 4]) -> (Int, Int) budget steps 1 total { let mut keep: [Int; max 1M] = []; for part in p.split(\",\") { if keep.len() < 1000000 { if rows.len() < 4 { keep.push(part.len()); rows.push((part, keep.len(), part.trim())); } } } (keep.len(), rows.len()) }";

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

    // 缓冲区（S24）：满了还加、取或者改还没放进去的成员，都停——照它现在有几个比，不是照最多能放几个。
    let grown = load("probe t(p: Str max 40, q: Str max 40) -> Int budget steps 1 total { let mut xs: [Int; max 3] = []; for part in p.split(\",\") { xs.push(part.len()); } let Some(i) = q.parse_int() else { return xs.len(); }; xs[i] }");
    assert_eq!([grown.call(&["a,bb,ccc", "x"]), grown.call(&["a,bb,ccc", "0"]), grown.call(&["a,bb,ccc", "2"]), grown.call(&["", "0"]), grown.call(&["a,bb", "1"])], [int(3), int(1), int(3), int(0), int(2)]);
    assert_eq!([grown.call(&["a,b,c,d", "x"]), grown.call(&["a,b,c,d", "0"]), grown.call(&[",,,,,,,,", "x"])], [Err(BROKEN), Err(BROKEN), Err(BROKEN)]);
    for i in ["2", "3", "4", "-1", "1000000", max, min, "2305843009213693952", "-2305843009213693952", "1152921504606846976"] {
        assert_eq!(grown.call(&["a,bb", i]), Err(BROKEN), "{i}");
    }
    let changed = load("probe t(p: Str max 40, q: Str max 40) -> Int budget steps 1 total { let mut xs: [Int; max 3] = []; for part in p.split(\",\") { xs.push(part.len()); } let Some(i) = q.parse_int() else { return xs.len(); }; xs[i] = 7; xs[0] * 10 + xs[xs.len() - 1] }");
    assert_eq!([changed.call(&["a,bb", "0"]), changed.call(&["a,bb", "1"]), changed.call(&["a,bb,ccc", "2"]), changed.call(&["a,bb,ccc", "1"])], [int(72), int(17), int(17), int(13)]);
    for i in ["2", "3", "-1", max, min, "2305843009213693952", "-2305843009213693952"] {
        assert_eq!(changed.call(&["a,bb", i]), Err(BROKEN), "{i}");
    }
    // 成员五个字宽的（整块搬的那条路）：满了以后的那一个没有写到缓冲区后面的变量上去。
    // 改一个成员：下标先算，值后算（解释器也是这个先后）。两边改的是同一个变量，先后一调换，改的就是另一格。
    // 几丁要的是“先判断下标、再改”，下标里带着赋值的它不放行，所以只能在这里试；数是照着程序手算的。
    let order = load("probe t(p: Str max 40) -> (Int, Int, Int) budget steps 1 total { let mut xs: [Int; max 4] = []; xs.push(0); xs.push(0); xs.push(0); let mut n = 0; xs[{ let i = n; n = 1; i }] = { n = 2; n + p.len() }; xs[{ let i = n; n = 0; i }] = { let v = n; n = 1; v + 7 }; (xs[0] + n, xs[1], xs[2]) }");
    assert_eq!([order.call(&["ab"]), order.call(&[""])], [Ok(Datum::Tuple(vec![Datum::Int(5), Datum::Int(0), Datum::Int(7)])), Ok(Datum::Tuple(vec![Datum::Int(3), Datum::Int(0), Datum::Int(7)]))]);
    let wide = load("probe t(p: Str max 40) -> (Int, Str, Int) budget steps 1 total { let mut rows: [(Str, Str, Int); max 2] = []; let guard = 77; for part in p.split(\",\") { rows.push((part, p, part.len())); } let (a, _, n) = rows[rows.len() - 1]; (n, a, guard) }");
    assert_eq!(wide.call(&["x,yy"]), Ok(Datum::Tuple(vec![Datum::Int(2), Datum::Str("yy".into()), Datum::Int(77)])));
    assert_eq!([wide.call(&["x,yy,zzz"]), wide.call(&["a,b,c,d,e,f,g"])], [Err(BROKEN), Err(BROKEN)]);

    // 借来的缓冲区（S26）：函数里满了还加、取或者改还没放进去的，也停；停在里面那一层，外面也没有结果。
    let lent = load("fn put(xs: &mut [Int; max 3], n: Int) -> Int { xs.push(n); xs.len() } fn get(xs: &mut [Int; max 3], i: Int) -> Int { xs[i] } fn set(xs: &mut [Int; max 3], i: Int) -> Int { xs[i] = 50; 0 } probe t(p: Str max 40, q: Str max 40) -> Int budget steps 1 total { let mut xs: [Int; max 3] = []; let guard = 9; for part in p.split(\",\") { let _ = put(&mut xs, part.len()); } let Some(i) = q.parse_int() else { return xs.len() * 10 + guard; }; let old = get(&mut xs, i); let _ = set(&mut xs, i); old * 100 + xs[i] }");
    assert_eq!([lent.call(&["a,bb,ccc", "x"]), lent.call(&["a,bb,ccc", "0"]), lent.call(&["a,bb,ccc", "2"]), lent.call(&["", "0"]), lent.call(&["a,bb", "1"])], [int(39), int(150), int(350), int(50), int(250)]);
    assert_eq!([lent.call(&["a,b,c,d", "x"]), lent.call(&["a,b,c,d", "0"]), lent.call(&[",,,,,,,,", "x"])], [Err(BROKEN), Err(BROKEN), Err(BROKEN)]);
    for i in ["2", "3", "4", "-1", "1000000", max, min, "2305843009213693952", "-2305843009213693952", "1152921504606846976"] {
        assert_eq!(lent.call(&["a,bb", i]), Err(BROKEN), "{i}");
    }

    // 一句话里用到两个借来的：下标和放进去的值都从另一个里取。先找好了这一个在哪儿再去算那些，地址就被冲掉了。
    let two = load("fn mix(a: &mut [Int; max 4], b: &mut [Int; max 4], i: Int) -> Int { a[b[i]] = b[b[i]] + 100; a[b[i]] } probe t(p: Str max 40, q: Str max 40) -> (Int, Int, Int) budget steps 1 total { let mut a: [Int; max 4] = []; let mut b: [Int; max 4] = []; for part in p.split(\",\") { let Some(n) = part.parse_int() else { continue; }; a.push(n * 10); b.push(n); } let Some(i) = q.parse_int() else { return (0, 0, 0); }; let got = mix(&mut a, &mut b, i); (got, a[2], b[2]) }");
    let three = |a, b, c| Ok(Datum::Tuple(vec![Datum::Int(a), Datum::Int(b), Datum::Int(c)]));
    assert_eq!([two.call(&["1,2,3", "0"]), two.call(&["1,2,0", "1"]), two.call(&["2,0,1", "2"])], [three(102, 30, 3), three(100, 100, 0), three(100, 10, 1)]);
    assert_eq!([two.call(&["1,2,3", "2"]), two.call(&["1,2,3", "3"]), two.call(&["1,-1,3", "1"])], [Err(BROKEN), Err(BROKEN), Err(BROKEN)]);

    // 成员是字节的缓冲区（S26）：放进去的数不在 0 到 255 里就停，不会悄悄截掉高位；满了、下标越界的照样停。
    // 往外面给的缓冲区里写的也一样——它两头的字、没放东西的地方，`fill` 每一次都看过没有动。
    let bytes = load("probe t(p: Str max 200, q: Str max 40, out: &mut [Byte; max 11]) -> Int budget steps 1 total { let mut own: [Byte; max 11] = []; for part in p.split(\",\") { let Some(n) = part.parse_int() else { continue; }; own.push(n); out.push(n); } let Some(i) = q.parse_int() else { return own.len(); }; out[i] = own[i] + 1; out[i] * 1000 + own[i] }");
    let ten = "0,1,2,3,4,5,6,7,8,255";
    assert_eq!(bytes.fill(&[ten, "x"]), Ok((Datum::Int(10), vec![Filled::Bytes(vec![0, 1, 2, 3, 4, 5, 6, 7, 8, 255])])));
    assert_eq!(bytes.fill(&[ten, "8"]), Ok((Datum::Int(9008), vec![Filled::Bytes(vec![0, 1, 2, 3, 4, 5, 6, 7, 9, 255])])));
    assert_eq!(bytes.fill(&["", "x"]), Ok((Datum::Int(0), vec![Filled::Bytes(Vec::new())])));
    assert_eq!(bytes.call(&["1,1,1,1,1,1,1,1,1,1,1", "10"]), int(2001));
    assert_eq!(bytes.call(&["1,1,1,1,1,1,1,1,1,1,1,1", "x"]), Err(BROKEN));
    // 255 加 1 放不回去；下标等于个数的、负的、大得离谱的。
    for i in ["9", "10", "11", "-1", max, min, "2305843009213693952"] {
        assert_eq!(bytes.call(&[ten, i]), Err(BROKEN), "{i}");
    }
    for n in ["256", "-1", "257", "511", "65536", "4294967296", "-256", max, min] {
        assert_eq!(bytes.call(&[n, "x"]), Err(BROKEN), "{n}");
        assert_eq!(bytes.call(&[&format!("1,{n}"), "0"]), Err(BROKEN), "{n}");
    }
    // 外面给的地方：进来先清成空的，哪怕这一次文字太长、一句也没跑。
    let short = load("probe t(p: Str max 3, out: &mut [Int; max 2]) -> Int budget steps 1 total { out.push(p.len()); 0 }");
    assert_eq!([short.fill(&["ab"]), short.fill(&["abcd"])], [Ok((Datum::Int(0), vec![Filled::Items(vec![Datum::Int(2)])])), Err(TOO_LONG)]);

    // 文字的下标（S22）：照这段文字现在有多少字节比。负的、等于字节数的、大得多的，都停；在里面的照常，最后一个字节也取得到。
    let byte = load("probe t(p: Str max 40, q: Str max 40) -> Int budget steps 1 total { let Some(i) = q.parse_int() else { return -1; }; p[i] }");
    assert_eq!([byte.call(&["abc", "0"]), byte.call(&["abc", "2"]), byte.call(&["一", "2"]), byte.call(&["\0", "0"]), byte.call(&["abc", "x"])], [int(97), int(99), int(0x80), int(0), int(-1)]);
    for i in ["3", "4", "40", "-1", "1000000", max, min, "2305843009213693952", "-2305843009213693952", "1152921504606846976"] {
        assert_eq!(byte.call(&["abc", i]), Err(BROKEN), "{i}");
    }
    assert_eq!([byte.call(&["", "0"]), byte.call(&["", "-1"])], [Err(BROKEN), Err(BROKEN)]);
    // 切出来的一截上取：比的是这一截的字节数，不是原文的。
    let piece = load("probe t(p: Str max 40, q: Str max 40) -> Int budget steps 1 total { let Some(i) = q.parse_int() else { return -1; }; let Some((head, _)) = p.split_once(\":\") else { return -2; }; head[i] }");
    assert_eq!([piece.call(&["ab:cd", "0"]), piece.call(&["ab:cd", "1"]), piece.call(&["ab:cd", "2"]), piece.call(&["ab:cd", "3"]), piece.call(&[":cd", "0"]), piece.call(&["ab:cd", "-1"])], [int(97), int(98), Err(BROKEN), Err(BROKEN), Err(BROKEN), Err(BROKEN)]);
    // `substr` 不会停，只会说没有：数是随便给的，装不下的、负的、越出去的、切在半个字上的都是 None。
    let cut = load("probe t(p: Str max 40, q: Str max 40, r: Str max 40) -> Option<Str> budget steps 1 total { let (Some(from), Some(len)) = (q.parse_int(), r.parse_int()) else { return Some(\"?\"); }; p.substr(from, len) }");
    let (some, none) = (|s: &str| Ok(Datum::Some(Box::new(Datum::Str(s.into())))), Ok(Datum::None));
    assert_eq!([cut.call(&["abc", "0", "3"]), cut.call(&["abc", "1", "2"]), cut.call(&["abc", "3", "0"]), cut.call(&["abc", "0", "0"]), cut.call(&["", "0", "0"]), cut.call(&["一二", "3", "3"]), cut.call(&["一二", "0", "6"])], [some("abc"), some("bc"), some(""), some(""), some(""), some("二"), some("一二")]);
    for (from, len) in [("0", "4"), ("4", "0"), ("3", "1"), ("-1", "1"), ("0", "-1"), ("-1", "-1"), (max, "1"), ("1", max), (max, max), (min, "0"), ("0", min), (min, min), (max, min), ("2", max)] {
        assert_eq!(cut.call(&["abc", from, len]), none, "{from} {len}");
    }
    for (from, len) in [("1", "2"), ("2", "1"), ("0", "1"), ("0", "2"), ("0", "4"), ("0", "5"), ("1", "5"), ("3", "1"), ("3", "2"), ("4", "2"), ("5", "1"), ("1", "0"), ("2", "0"), ("4", "0"), ("5", "0")] {
        assert_eq!(cut.call(&["一二", from, len]), none, "{from} {len}");
    }
    // 两个字节的字符、四个字节的字符：每一个后半截都认得出来。
    for (from, len) in [("1", "1"), ("0", "1"), ("1", "0"), ("2", "1"), ("2", "2"), ("2", "3"), ("3", "3"), ("4", "2"), ("5", "1"), ("3", "0"), ("4", "0"), ("5", "0")] {
        assert_eq!(cut.call(&["é😀", from, len]), none, "{from} {len}");
    }
    assert_eq!([cut.call(&["é😀", "0", "2"]), cut.call(&["é😀", "2", "4"]), cut.call(&["é😀", "2", "0"]), cut.call(&["é😀", "6", "0"])], [some("é"), some("😀"), some(""), some("")]);
}

/// 调用自己的函数（S25），深度没有守住的：几丁会拒，跳过几丁直接编成机器码，减过了头、一进来就不在范围里的都停下。
/// 次数用完了不是出事，交出写好的那个值。
#[test]
fn a_depth_that_got_away_stops_instead_of_going_on() {
    let load = |text: &str| {
        let program = wye_types::check_source(text).unwrap_or_else(|d| panic!("{}\n{text}", d.msg));
        assert!(chitin::check(program.clone()).is_err(), "{text}");
        Loaded::new(compile_typed(&program).unwrap())
    };
    let int = |n: i64| Ok(Datum::Int(n));
    // 停不停只看 n，不看深度：n 比深度大，就会减到下限以下。
    let slipping = |lo: i64, calls: u32| load(&format!("fn down(n: Int, depth: Int) -> Int requires depth >= {lo} && depth <= 8 decreases depth calls {calls} else -7 {{ if n <= 0 {{ return depth; }} down(n - 1, depth - 1) }} probe t(p: Str max 40, q: Str max 40) -> Int budget steps 1 total {{ let (Some(n), Some(d)) = (p.parse_int(), q.parse_int()) else {{ return -1; }}; down(n, d) }}"));
    let t = slipping(0, 100);
    assert_eq!([t.call(&["0", "8"]), t.call(&["3", "8"]), t.call(&["8", "8"]), t.call(&["0", "0"])], [int(8), int(5), int(0), int(0)]);
    assert_eq!([t.call(&["9", "8"]), t.call(&["1", "0"]), t.call(&["1000", "8"])], [Err(BROKEN), Err(BROKEN), Err(BROKEN)]);
    for d in ["9", "-1", "1000000", "9223372036854775807", "-9223372036854775808"] {
        assert_eq!(t.call(&["0", d]), Err(BROKEN), "{d}");
    }
    let t = slipping(3, 100);
    assert_eq!([t.call(&["5", "8"]), t.call(&["6", "8"]), t.call(&["0", "3"]), t.call(&["0", "2"])], [int(3), Err(BROKEN), int(3), Err(BROKEN)]);
    // 最多三遍：第四次调用交出 -7。同一个探针再调用一次，次数从头数起。
    let t = slipping(0, 3);
    assert_eq!([t.call(&["2", "8"]), t.call(&["3", "8"]), t.call(&["8", "8"]), t.call(&["2", "8"])], [int(6), int(-7), int(-7), int(6)]);
    // 次数和深度一起到头：先看深度。
    assert_eq!(t.call(&["3", "2"]), Err(BROKEN));
    // 深度没有变小（`depth - 0`、`depth - (-1)`）：语法写得出前一种，类型那一层会拒，所以改编好的核心表示。
    // 一直在范围里，靠上下限看不出来；放过去的话，栈就不止那么多层了。
    let mut program = wye_types::check_source("fn down(n: Int, depth: Int) -> Int requires depth >= 0 && depth <= 8 decreases depth calls 100 else -7 { if n <= 0 { return depth; } down(n - 1, depth - 1) } probe t(p: Str max 40, q: Str max 40) -> Int budget steps 1 total { let (Some(n), Some(d)) = (p.parse_int(), q.parse_int()) else { return -1; }; down(n, d) }").unwrap();
    for less in [0, -1] {
        let Some(ExprKind::Invoke(_, args)) = program.funcs[0].body.tail.as_mut().map(|e| &mut e.kind) else { panic!() };
        let ExprKind::Binary(_, _, k) = &mut args[1].kind else { panic!() };
        k.kind = ExprKind::Int(less);
        assert!(chitin::check(program.clone()).is_err());
        let t = Loaded::new(compile_typed(&program).unwrap());
        assert_eq!([t.call(&["0", "2"]), t.call(&["1", "2"]), t.call(&["5", "2"]), t.call(&["1", "8"])], [int(2), Err(BROKEN), Err(BROKEN), Err(BROKEN)], "{less}");
    }
}

#[test]
fn only_probes_it_can_carry_become_machine_code() {
    let refused = |text: &str| compile(&admit(text).unwrap()).unwrap_err();
    assert!(refused("check t() -> Finding budget steps 1 total { Finding::pass() }").contains("是一项检查，不是探针"));
    // 交出文字、却一段文字都不收的公理：它交出来的文字没有地方可查来历，不收。
    let why = refused("axiom fn x_name(n: Int) -> Str max 4 budget steps 3; probe t(p: Str max 1) -> Str budget steps 1 total { if p.is_empty() { x_name(1) } else { x_name(2) } }");
    assert!(why.contains("用了公理 `x_name`：它交出文字，却没有一个带文字的参数") && why.contains("wye rust"), "{why}");
    // 用了公理的：调用外面的那几处空着，记在账上；能自己跑的程序出不了；给链接器的文件里几个探针说的得是同一个函数。
    let calls = |name: &str, decl: &str| compile(&admit(&format!("{decl} probe {name}(p: Str max 9) -> Int budget steps 1 total {{ if p.is_empty() {{ outside_fn(1) }} else {{ outside_fn(2) + outside_fn(3) }} }}")).unwrap()).unwrap();
    let one = calls("one", "axiom fn outside_fn(n: Int) -> Int ensures result >= 0 && result <= 9 budget steps 5;");
    let [called] = one.outside.as_slice() else { panic!("{:?}", one.outside) };
    assert_eq!((called.name.as_str(), called.arg_words, called.out_words, called.sites.len()), ("outside_fn", 1, 1, 3));
    assert!(called.sites.iter().all(|at| one.code[at - 1..at + 4] == [0xE8, 0, 0, 0, 0]));
    let why = wye_native::executable(&one).unwrap_err();
    assert!(why.contains("用了公理 `outside_fn`") && why.contains("不带 --exe") && why.contains("wye_axiom_outside_fn"), "{why}");
    let same = calls("two", "axiom fn outside_fn(n: Int) -> Int ensures result >= 0 && result <= 9 budget steps 6;");
    assert!(wye_native::object(&[one.clone(), same]).is_ok());
    let other = compile(&admit("axiom fn outside_fn(t: Str max 9) -> Int ensures result >= 0 && result <= 9 budget steps 5; probe three(p: Str max 9) -> Int budget steps 1 total { outside_fn(p) }").unwrap()).unwrap();
    let why = wye_native::object(&[one.clone(), other]).unwrap_err();
    assert!(why.contains("都用了公理 `outside_fn`，写的却不一样"), "{why}");
    let clash = calls("axiom_outside_fn", "axiom fn outside_fn(n: Int) -> Int ensures result >= 0 && result <= 9 budget steps 5;");
    assert!(wye_native::object(&[clash]).unwrap_err().contains("是同一个名字 wye_axiom_outside_fn"));
    // 没有用公理的：账上是空的。
    assert!(compile(&admit("probe t(p: Str max 1) -> Bool budget steps 1 total { p.is_empty() }").unwrap()).unwrap().outside.is_empty());
    // 名字要当符号名用：几丁不管名字，这里拦。
    let mut program = wye_types::check_source("probe t(p: Str max 1) -> Bool budget steps 1 total { p.is_empty() }").unwrap();
    program.name = "a b".into();
    assert!(compile_typed(&program).unwrap_err().contains("探针不能叫"));

    // 往外写的：一段文字、一个字节的缓冲区那一种是从标准输入读、往标准输出写的；别的样子照旧从命令行收文字，缓冲区印在结果后面。
    // 两种都出得了（跑起来对不对，在 Linux 上另外试）。缓冲区放在程序自己的一块内存里，加起来超过 512 MB 的不出。
    let writes = |params: &str| compile(&admit(&format!("probe t({params}) -> Int budget steps 1 total {{ if p.is_empty() {{ out.push(1); }} out.len() }}")).unwrap()).unwrap();
    let reads = writes("p: Str max 9, out: &mut [Byte; max 3]");
    assert!(wye_native::reads_input(&reads) && wye_native::executable(&reads).is_ok());
    let listed = writes("p: Str max 9, out: &mut [Int; max 3]");
    assert!(!wye_native::reads_input(&listed) && wye_native::executable(&listed).is_ok());
    let two = compile(&admit("probe t(p: Str max 9, q: Str max 9, out: &mut [Byte; max 3]) -> Int budget steps 1 total { if p == q { out.push(1); } out.len() }").unwrap()).unwrap();
    assert!(!wye_native::reads_input(&two) && wye_native::executable(&two).is_ok());
    let wide = "(Str, Str, Str, Str, Str, Str, Str, Str)";
    let huge = compile(&admit(&format!("probe t(p: Str max 9, a: &mut [{wide}; max 1M], b: &mut [{wide}; max 1M], c: &mut [{wide}; max 1M], d: &mut [{wide}; max 1M]) -> Int budget steps 1 total {{ p.len() + a.len() + b.len() + c.len() + d.len() }}")).unwrap()).unwrap();
    let why = wye_native::executable(&huge).unwrap_err();
    assert!(why.contains("自己就能跑的程序里最多放 512 MB") && why.contains("不带 --exe"), "{why}");
    assert!(wye_native::object(&[huge]).is_ok());

    // 帧是开在调用的一方的栈上的，有多大是说得出来的数：三个最多 256 段文字的数组，每个 513 个字。
    let arrays = |n: usize| {
        let mut body = String::from("let mut n = 0; ");
        for i in 0..n {
            body += &format!("let a{i} = p.split(\",\").collect(max: 256); match a{i} {{ Some(x) => {{ n += x.len(); }} None => {{}} }} ");
        }
        format!("probe t(p: Str max 40) -> Int budget steps 1 total {{ {body} n }}")
    };
    let small = compile(&admit(&arrays(3)).unwrap()).unwrap();
    assert!(small.frame > 3 * 514 * 8 && small.frame < 8 * 514 * 8, "{}", small.frame);
    assert_eq!(Loaded::new(small).call(&["a,b"]), Ok(Datum::Int(6)));
    // 缓冲区大得多：最多 65,536 段文字的一个就是 1 MB 出头。变量和算到一半的值加起来超过 64 MB 的不编。
    let buffers = |n: usize| {
        let mut body = String::from("let mut n = 0; ");
        for i in 0..n {
            body += &format!("let mut b{i}: [Str; max 65536] = []; b{i}.push(p); n += b{i}.len(); ");
        }
        format!("probe t(p: Str max 40) -> Int budget steps 1 total {{ {body} n }}")
    };
    let large = compile(&admit(&buffers(2)).unwrap()).unwrap();
    assert!(large.frame > 2 << 20 && large.frame < (2 << 20) + 4096 && large.stack > large.frame, "{}", large.frame);
    // 自己就能跑的程序：要的栈不到 4 MB 的用系统给的那一块，文件里只有机器码那一段和“栈不能执行”的记号；
    // 超过的自己带一块，文件里多一段（不占地方，全是零），大小是探针要的栈往上凑成整页、多不出两页。
    let segments = |file: &[u8]| -> Vec<(u32, u64, u64, u64)> {
        let word = |at: usize, n: usize| file[at..at + n].iter().rev().fold(0u64, |sum, b| sum << 8 | u64::from(*b));
        (0..word(56, 2) as usize).map(|i| 64 + 56 * i).map(|at| (word(at, 4) as u32, word(at + 16, 8), word(at + 32, 8), word(at + 40, 8))).collect()
    };
    let fits = wye_native::executable(&large).unwrap();
    assert!(matches!(segments(&fits)[..], [(1, 0x40_0000, ..), (0x6474_E551, ..)]), "{:x?}", segments(&fits));
    let big = compile(&admit(&buffers(4)).unwrap()).unwrap();
    assert!(big.stack > wye_native::MAX_OWN_STACK);
    let carried = wye_native::executable(&big).unwrap();
    let [(1, 0x40_0000, ..), (1, at, 0, size), (0x6474_E551, ..)] = segments(&carried)[..] else { panic!("{:x?}", segments(&carried)) };
    assert!(at + size == 0x4800_0000 && size % 4096 == 0 && size > big.stack && size < big.stack + 3 * 4096, "{at:x} {size} {}", big.stack);
    // 帧有 48 MB 的、调用自己一层层压下去有 5 MB 多的、从标准输入读的、缓冲区印在结果后面的：四个都自己带栈；后两个另有读写用的那一块，排在栈的前面。
    for (source, given, loads) in [(WIDE_FRAME, "abc", 2), (DEEP_STACK, "abcd", 2), (WIDE_FILTER, "abcde", 3), (WIDE_ROWS, "a, b ,c", 3)] {
        let a = admit(source).unwrap_or_else(|| panic!("手写的要能过：{source}"));
        let native = compile(&a).unwrap();
        assert!(native.stack > wye_native::MAX_OWN_STACK, "{source}");
        let all = segments(&wye_native::executable(&native).unwrap());
        assert_eq!(all.iter().filter(|s| s.0 == 1).count(), loads, "{all:x?}");
        let (_, at, _, size) = all[loads - 1];
        assert!(at + size == 0x4800_0000 && size > native.stack && all[..loads].windows(2).all(|w| w[0].1 + w[0].3 <= w[1].1), "{all:x?}");
        assert_ne!(self::same(source, &a, &load(source, &a), &[given]), "TooLong");
    }
    // 真的在这么大的帧上跑一遍。
    assert_eq!(Loaded::new(large).call(&["a,b"]), Ok(Datum::Int(2)));
    assert!(compile(&admit(&buffers(61)).unwrap()).is_ok());
    assert!(refused(&buffers(64)).contains("超过了 64 MB"));
    // 调用自己的函数每多跑一层，它的缓冲区就要在栈上另存一份：帧才 1 MB 出头，层数一多加起来照样超过 64 MB。
    let layers = |n: usize| format!("fn f(depth: Int) -> Int requires depth >= 0 && depth <= {n} decreases depth calls 70 else 0 {{ if depth <= 0 {{ return 0; }} let mut xs: [Str; max 65536] = []; xs.push(\"a\"); if f(depth - 1) > 5 {{ return 1; }} xs.len() }} probe t(p: Str max 1) -> Int budget steps 1 total {{ if p.is_empty() {{ f(1) }} else {{ f({n}) }} }}");
    let deep = compile(&admit(&layers(40)).unwrap()).unwrap();
    assert!(deep.frame < 2 << 20 && deep.stack > 40 << 20 && deep.stack < 42 << 20, "{} {}", deep.frame, deep.stack);
    let why = refused(&layers(64));
    assert!(why.contains("调用自己的函数要的栈太大了") && why.contains("超过了 64 MB"), "{why}");
}

/// 外面的函数交出来的东西，解释器那一层写不出来的几种：乱指的地址、切在字的中间、不是 0 也不是 1 的标记。
/// 这里的函数是照机器码那一层的约定直接写的。探针要么照常用它交出来的值，要么没有结果——不会去读它乱指的地方。
#[test]
fn what_comes_back_from_outside_is_looked_at() {
    use jit::raw::{cut, flags, maybe, stale, MODE};
    use std::sync::atomic::Ordering::Relaxed;
    let a = admit("axiom fn cut(t: Str max 100) -> Str max 8 budget steps 5; probe t(p: Str max 40) -> Str budget steps 1 total { cut(p) }").unwrap();
    let loaded = Loaded::with(compile(&a).unwrap(), |_| Outsider::Raw(cut));
    let text = |s: &str| Ok(Datum::Str(s.into()));
    // 给它的那段文字前后都还有别的字节（也都是正经的文字）：往前、往后多拿一点，读到的不是乱的，只是不该拿。
    let ask = |mode: u64, given: &str| {
        MODE.store(mode, Relaxed);
        let around = format!("x{given}xyz");
        loaded.call(&[&around[1..1 + given.len()]])
    };
    // 开头的两个字节：切在字符的边界上就行，切在一个字的中间不行。
    assert_eq!([ask(0, "abc"), ask(0, "é"), ask(0, "aé"), ask(0, "a"), ask(0, "")], [text("ab"), text("é"), Err(BROKEN), text("a"), text("")]);
    // 从第二个字节起的一个字节；头一个字节。
    assert_eq!([ask(1, "ab"), ask(1, "éa"), ask(1, "aé"), ask(2, "ab"), ask(2, "é"), ask(2, "一")], [text("b"), Err(BROKEN), Err(BROKEN), text("a"), Err(BROKEN), Err(BROKEN)]);
    // 指着别处的文字（哪怕那里真的有文字）、比给它的长、从前面一个字节开始、紧挨在后面：都不是给它的那一段里的。
    assert_eq!([ask(3, "abc"), ask(4, "abc"), ask(5, "abc"), ask(11, "abc"), ask(12, "abc"), ask(14, "abc")], [Err(BROKEN), Err(BROKEN), Err(BROKEN), Err(BROKEN), Err(BROKEN), Err(BROKEN)]);
    // 空的文字不问来历：地址是乱的也行，交出去的是我们自己的地址（读结果的时候核对过它指在机器码里）。什么都没写的也是空的。
    assert_eq!([ask(6, "abc"), ask(8, "abc"), ask(99, "abc")], [text(""), text(""), text("")]);
    // 比它说的最长 8 字节长。
    assert_eq!([ask(7, "abcdefghijkl"), ask(9, "abcdefgh"), ask(9, "abcdefghi"), ask(13, "abc")], [Err(BROKEN), text("abcdefgh"), Err(BROKEN), Err(BROKEN)]);
    // 后半截，一直到末尾。
    assert_eq!([ask(10, "aé"), ask(10, "éa"), ask(10, "一二")], [text("é"), Err(BROKEN), Err(BROKEN)]);

    let a = admit("axiom fn flags(n: Int) -> (Bool, Option<Int>, Result<Int, Bool>) budget steps 5; probe t(p: Str max 40) -> (Bool, Option<Int>, Result<Int, Bool>) budget steps 1 total { flags(if p.is_empty() { 0 } else { 1 }) }").unwrap();
    let loaded = Loaded::with(compile(&a).unwrap(), |_| Outsider::Raw(flags));
    let ask = |mode: u64| {
        MODE.store(mode, Relaxed);
        loaded.call(&[""])
    };
    let all = |b: bool, o: Datum, r: Datum| Ok(Datum::Tuple(vec![Datum::Bool(b), o, r]));
    assert_eq!(ask(0), all(true, Datum::Some(Box::new(Datum::Int(5))), Datum::Ok(Box::new(Datum::Int(7)))));
    // 标记说“没有”的时候，后面的字里是什么不看。
    assert_eq!(ask(4), all(false, Datum::None, Datum::Err(Box::new(Datum::Bool(true)))));
    assert_eq!(ask(6), all(false, Datum::None, Datum::Ok(Box::new(Datum::Int(3)))));
    for mode in [1, 2, 3, 5, 7, 8, 9] {
        assert_eq!(ask(mode), Err(BROKEN), "{mode}");
    }

    // 装在 Option 里的文字：说“有”的，里面那一段照样查来历、查长短；说“没有”的，后面两个字里是什么都不看。
    let a = admit("axiom fn maybe(t: Str max 100) -> Option<Str> max 8 budget steps 5; probe t(p: Str max 40) -> Option<Str> budget steps 1 total { maybe(p) }").unwrap();
    let loaded = Loaded::with(compile(&a).unwrap(), |_| Outsider::Raw(maybe));
    let ask = |mode: u64, given: &str| {
        MODE.store(mode, Relaxed);
        loaded.call(&[given])
    };
    let some = |s: &str| Ok(Datum::Some(Box::new(Datum::Str(s.into()))));
    assert_eq!([ask(0, "abc"), ask(0, ""), ask(1, "abc"), ask(2, "abcdefghijkl"), ask(3, "abc")], [some("ab"), some(""), Err(BROKEN), Err(BROKEN), Err(BROKEN)]);
    assert_eq!([ask(4, "abc"), ask(5, "abc"), ask(6, "abc")], [Ok(Datum::None), Ok(Datum::None), Ok(Datum::None)]);

    // 文字得是**这一次**给它的：上一次给过的那一段，这一次没给，就不算——哪怕那段文字还好好的在那里
    // （参数在帧里的那一格上一次用过，地址还留在里面；标记说“没有”，就不能拿它当来历）。
    let a = admit("axiom fn stale(t: Option<Str> max 40) -> Str max 40 budget steps 5; probe t(p: Str max 40, q: Str max 40) -> (Str, Str) budget steps 1 total { let first = stale(Some(p)); let second = if q.is_empty() { stale(None) } else { stale(Some(q)) }; (first, second) }").unwrap();
    // 这条测试靠的是：两次调用的参数算在帧里的同一格上。
    let loaded = Loaded::with(compile(&a).unwrap(), |_| Outsider::Raw(stale));
    let both = |a: &str, b: &str| Ok(Datum::Tuple(vec![Datum::Str(a.into()), Datum::Str(b.into())]));
    assert_eq!([loaded.call(&["abc", "xy"]), loaded.call(&["abc", ""]), loaded.call(&["", ""])], [both("abc", "xy"), Err(BROKEN), both("", "")]);
}

/// 给它的不是文字（调用的一方不守约定）：结果不作数，可是它读的还是只有给它的那几个字节。
/// 每一段都单独放在两页碰不得的内存中间，贴着前面放一遍、贴着后面放一遍：多读一个字节，这条测试的进程当场就死。
#[test]
fn whatever_the_bytes_only_what_was_given_is_read() {
    let source = r#"probe mixed(p: Str max 64, q: Str max 64) -> (Int, Int, Option<Int>, Bool, Bool, Option<Str>, Int) budget steps 1 total { let t = p.trim(); let mut n = 0; for line in p.lines() { n += line.trim().len(); } for part in p.split(q) { n += part.len(); } let first = if t.len() > 0 { t[0] } else { 0 }; (t.len() + first, n, t.parse_int(), p.contains(q) || p.starts_with(q) || p.ends_with(q), p.eq_ignore_case(q) || p == q, p.substr(1, 2), match p.split_once(q) { Some((a, b)) => a.len() + b.trim().len(), None => -1 }) }"#;
    let a = admit(source).unwrap();
    let loaded = load(source, &a);
    // 认空白、认数字、认行的那几段机器码里要紧的字节。
    let alphabet: &[u8] = &[b' ', b'\t', b'\n', b'\r', b'+', b'-', b'0', b'9', b'a', 0x80, 0x81, 0x85, 0x8A, 0x9A, 0x9F, 0xA0, 0xA8, 0xAF, 0xC2, 0xE1, 0xE2, 0xE3, 0xF0, 0xFF];
    // 三个字节以内的每一种，再加三千段长一点的。
    let mut cases: Vec<Vec<u8>> = vec![Vec::new()];
    for a in alphabet {
        cases.push(vec![*a]);
        for b in alphabet {
            cases.push(vec![*a, *b]);
            cases.extend(alphabet.iter().map(|c| vec![*a, *b, *c]));
        }
    }
    let mut rng = Rng(0x27_fe2ce);
    for _ in 0..3000 {
        let n = rng.below(9) + 4;
        cases.push((0..n).map(|_| alphabet[rng.below(alphabet.len())]).collect());
    }
    let mut calls = 0;
    for (i, bytes) in cases.iter().enumerate() {
        let other = &cases[(i * 7 + 3) % cases.len()];
        for front in [true, false] {
            for q in [&other[..], &b","[..], &[][..]] {
                // 长度都在 `max` 以内，几丁核对过的那些事（下标、算术）不靠它是不是文字：每一次都有结果。
                assert_eq!(loaded.poke(&[bytes, q], front), wye_native::OK, "{bytes:02x?} {q:02x?}");
                calls += 1;
            }
        }
    }
    println!("不管是不是文字：{} 段字节，{calls} 次调用，读的都只是给它的那几个字节", cases.len());
    assert!(calls > 100_000);
}

/// 往外面给的缓冲区怎么摆，也是写给用的人看的。
#[test]
fn the_layout_of_what_is_handed_out_is_spelled_out() {
    let a = admit("probe t(p: Str max 9, out: &mut [Byte; max 11], rows: &mut [(Str, Int); max 5]) -> Int budget steps 1 total { out.push(1); rows.push((p, 1)); out.len() }").unwrap();
    let native = compile(&a).unwrap();
    // 11 个字节占两个字，前面一个字的个数；五行、每行三个字。
    assert_eq!(native.outs.iter().map(|o| (o.name.as_str(), o.max, o.words)).collect::<Vec<_>>(), [("out", 11, 3), ("rows", 5, 16)]);
    assert_eq!(wye_native::layout_out(&native.outs[0]).unwrap(), "  第 0 个字：现在有几个成员（探针一进来清成零）\n  从第 1 个字起：最多 11 个字节，一个挨一个\n");
    assert_eq!(
        wye_native::layout_out(&native.outs[1]).unwrap(),
        "  第 0 个字：现在有几个成员（探针一进来清成零）\n\
         \x20 从第 1 个字起：最多 5 个成员，每个 3 个字：\n\
         \x20   第 0 个字：成员的第 0 个成员的地址\n\
         \x20   第 1 个字：成员的第 0 个成员的字节数\n\
         \x20   第 2 个字：成员的第 1 个成员（整数）\n"
    );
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
    // 自己定义的类型：struct 是成员一个挨一个；enum 前面多一个字，说是第几种情况。
    let tokens = admit(WRITTEN.iter().find(|t| t.contains("probe tokened")).unwrap()).unwrap();
    let Ty::Tuple(parts) = &tokens.program().ret else { panic!() };
    assert_eq!(wye_native::words(&parts[0]), Ok(4));
    assert_eq!(
        wye_native::layout(&parts[0]).unwrap(),
        "  第 0 个字：结果是哪一种（0 是 Ok，1 是 Err）\n\
         \x20 第 1 个字：结果是 Ok 时里面的值的 kind 成员是哪一种（0 是 Name，1 是 Number，2 是 Equals）\n\
         \x20 第 2 个字：结果是 Ok 时里面的值的 text 成员的地址\n\
         \x20 第 3 个字：结果是 Ok 时里面的值的 text 成员的字节数\n\
         \x20 第 1 个字：结果是 Err 时里面的值是哪一种（0 是 Empty，1 是 BadChar）\n\
         \x20 第 2 个字：结果是 Err 时里面的值是 BadChar 时的第 0 个值（整数）\n\
         \x20 第 3 个字：结果是 Err 时里面的值是 BadChar 时的第 1 个值（整数）\n"
    );
    // 只有一种情况的 enum 没有那个字；各种情况宽窄不一样的，留的是最宽的那一个。
    let records = admit(WRITTEN.iter().find(|t| t.contains("probe records")).unwrap()).unwrap();
    let Ty::Tuple(parts) = &records.program().ret else { panic!() };
    assert_eq!(parts.iter().map(|t| wye_native::words(t).unwrap()).collect::<Vec<_>>(), [6, 3, 6, 5]);
    assert_eq!(
        wye_native::layout(&parts[1]).unwrap(),
        "  第 0 个字：结果的第 0 个值（整数）\n\
         \x20 第 1 个字：结果的第 1 个值的地址\n\
         \x20 第 2 个字：结果的第 1 个值的字节数\n"
    );
    // 给外面的函数的那一块：各个参数一个挨一个。
    assert_eq!(
        wye_native::layout_args(&[Ty::Int, Ty::option(Ty::Str)]).unwrap(),
        "  第 0 个字：第 0 个参数（整数）\n\
         \x20 第 1 个字：第 1 个参数有没有（0 是 None，1 是 Some）\n\
         \x20 第 2 个字：第 1 个参数里面的值的地址\n\
         \x20 第 3 个字：第 1 个参数里面的值的字节数\n"
    );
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
    use wye_core::ty::Ty;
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

    /// 那个程序印出来的样子：文字是原样的字节夹在引号中间；自己定义的类型照 Wye 里造它的写法。
    fn shown(d: &Datum, ty: &Ty, out: &mut Vec<u8>) {
        let wrapped = |open: &str, x: &Datum, ty: &Ty, out: &mut Vec<u8>| {
            out.extend_from_slice(open.as_bytes());
            shown(x, ty, out);
            out.push(b')');
        };
        let listed = |items: &[Datum], tys: &[Ty], names: &[String], out: &mut Vec<u8>| {
            assert_eq!(items.len(), tys.len());
            for (i, (item, ty)) in items.iter().zip(tys).enumerate() {
                if i > 0 {
                    out.extend_from_slice(b", ");
                }
                if let Some(name) = names.get(i) {
                    out.extend_from_slice(format!("{name}: ").as_bytes());
                }
                shown(item, ty, out);
            }
        };
        match (d, ty) {
            (Datum::Int(n), Ty::Int) => out.extend_from_slice(n.to_string().as_bytes()),
            (Datum::Bool(b), Ty::Bool) => out.extend_from_slice(b.to_string().as_bytes()),
            (Datum::Str(s), Ty::Str) => {
                out.push(b'"');
                out.extend_from_slice(s.as_bytes());
                out.push(b'"');
            }
            (Datum::None, Ty::Option(_)) => out.extend_from_slice(b"None"),
            (Datum::Some(x), Ty::Option(t)) => wrapped("Some(", x, t, out),
            (Datum::Ok(x), Ty::Result(t, _)) => wrapped("Ok(", x, t, out),
            (Datum::Err(x), Ty::Result(_, e)) => wrapped("Err(", x, e, out),
            (Datum::Tuple(items), Ty::Unit) if items.is_empty() => out.extend_from_slice(b"()"),
            (Datum::Tuple(items), Ty::Tuple(tys)) => {
                out.push(b'(');
                listed(items, tys, &[], out);
                out.push(b')');
            }
            (Datum::Form(k, items), Ty::Def(def)) => {
                let v = &def.variants()[*k as usize];
                if def.record() {
                    out.extend_from_slice(format!("{} {{ ", def.name()).as_bytes());
                    listed(items, &v.fields, &v.names, out);
                    out.extend_from_slice(b" }");
                } else {
                    out.extend_from_slice(format!("{}::{}", def.name(), v.name).as_bytes());
                    if !items.is_empty() {
                        out.push(b'(');
                        listed(items, &v.fields, &[], out);
                        out.push(b')');
                    }
                }
            }
            _ => panic!("值和类型对不上：{d:?} 不是 {ty}"),
        }
    }

    /// 从命令行收文字的那一种程序该印出什么：结果一行；往外写的，后面一行一个缓冲区，`名字 = [成员, 成员]`，字节印成数。
    fn printed(native: &wye_native::Native, made: &chitin_run::Made) -> Vec<u8> {
        let mut out = Vec::new();
        shown(&made.0, &native.ret, &mut out);
        out.push(b'\n');
        assert_eq!(native.outs.len(), made.1.len());
        for (o, filled) in native.outs.iter().zip(&made.1) {
            out.extend_from_slice(format!("{} = [", o.name).as_bytes());
            let items: Vec<Datum> = match filled {
                Filled::Bytes(bytes) => bytes.iter().map(|b| Datum::Int(i64::from(*b))).collect(),
                Filled::Items(items) => items.clone(),
            };
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.extend_from_slice(b", ");
                }
                shown(item, if o.item == Ty::Byte { &Ty::Int } else { &o.item }, &mut out);
            }
            out.extend_from_slice(b"]\n");
        }
        out
    }

    fn written(dir: &std::path::Path, native: &wye_native::Native) -> PathBuf {
        let exe = dir.join(&native.name);
        std::fs::write(&exe, executable(native).unwrap()).unwrap();
        std::fs::set_permissions(&exe, std::fs::Permissions::from_mode(0o755)).unwrap();
        exe
    }

    #[test]
    #[ignore]
    fn the_program_prints_what_the_interpreter_says() {
        chitin::stack::with_stack(chitin_run::MOST_STACK, programs).unwrap();
    }

    fn programs() {
        let dir = scratch("exe");
        let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
        let (mut runs, mut kinds) = (0, BTreeMap::<i32, u32>::new());
        let mut listed = 0;
        for source in WRITTEN.iter().chain(PAIRS).chain(EXAMPLES).chain(gen::BUFFERS).chain(gen::RECURSIVE).chain(gen::LENT).chain(gen::OUTS) {
            let a = admit(source).unwrap();
            let native = compile(&a).unwrap();
            // 用了公理的出不了自己能跑的程序：外面的函数没有地方放。
            if a.program().axioms().next().is_some() {
                assert!(executable(&native).unwrap_err().contains("不带 --exe"));
                continue;
            }
            // 收一段文字、往一个字节的缓冲区里写的不从命令行上收文字：另外试（`a_probe_that_writes_bytes_becomes_a_filter`）。
            // 往外写的别的样子在这里：缓冲区印在结果后面。
            if wye_native::reads_input(&native) {
                continue;
            }
            listed += u32::from(!native.outs.is_empty());
            let exe = written(&dir, &native);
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
                let (want, status) = match fill_on_this_stack(&a, &texts.iter().map(String::as_str).collect::<Vec<_>>(), None).0 {
                    Ok(made) => (printed(&native, &made), 0),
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
        println!("跑了 {runs} 次：{kinds:?}；当中往外写、缓冲区印在结果后面的探针 {listed} 个");
        assert!(kinds[&0] > 1000 && kinds[&1] > 0 && listed > 1, "{kinds:?} {listed}");
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// 随机造的探针一个个出成程序（S27）：真的让 Linux 装进去跑，印出来的和解释器说的一字不差。
    /// 阶段三加的五样都在里面；往外写的，缓冲区印在结果后面。
    #[test]
    #[ignore]
    fn random_probes_become_programs_that_say_the_same() {
        chitin::stack::with_stack(chitin_run::MOST_STACK, random_programs).unwrap();
    }

    fn random_programs() {
        let count: u64 = std::env::var("WYE_RANDOM").ok().and_then(|n| n.parse().ok()).unwrap_or(400);
        let dir = scratch("random");
        let mut rng = Rng(0x27_5eed);
        let (mut built, mut runs, mut kinds) = (0u64, 0u64, BTreeMap::<i32, u64>::new());
        let (mut five_each, mut together, mut listed) = ([0u64; 5], [0u64; 6], 0u64);
        for i in 0..count {
            let (source, max) = Gen::pure_probe((i + 1).wrapping_mul(0x2545_f491_4f6c_dd1d), &format!("made_{i}"));
            let Some(a) = admit(&source) else { continue };
            if a.steps() >= 300_000 {
                continue;
            }
            let native = compile(&a).unwrap_or_else(|e| panic!("{e}\n{source}"));
            let exe = written(&dir, &native);
            built += 1;
            listed += u64::from(!native.outs.is_empty());
            let five = [a.program().uses_bytes(), a.program().uses_types(), a.program().uses_buffers(), a.program().uses_recursion(), gen::lends(a.program()) || a.program().outs > 0];
            for (n, used) in five_each.iter_mut().zip(five) {
                *n += u64::from(used);
            }
            together[five.iter().filter(|used| **used).count()] += 1;
            for _ in 0..6 {
                let texts = max.map(|max| text(&mut rng, max));
                // 命令行上的参数里放不了零字节。
                if texts.iter().any(|t| t.contains('\0')) {
                    continue;
                }
                let (want, status) = match fill_on_this_stack(&a, &[&texts[0], &texts[1]], None).0 {
                    Ok(made) => (printed(&native, &made), 0),
                    Err(Stop::InputTooLong) => (b"TooLong\n".to_vec(), 1),
                    Err(stop) => panic!("不该停：{stop:?}\n{source}"),
                };
                let got = run(Command::new(&exe).args(&texts));
                assert_eq!((String::from_utf8_lossy(&got.stdout), got.status.code()), (String::from_utf8_lossy(&want), Some(status)), "{texts:?}\n{source}");
                assert!(got.stdout == want && got.stderr.is_empty(), "{texts:?}\n{source}");
                *kinds.entry(status).or_default() += 1;
                runs += 1;
            }
            std::fs::remove_file(&exe).unwrap();
        }
        let [by_byte, typed, holding, calling, passing] = five_each;
        println!("随机造的探针出成程序 {built} 个，跑了 {runs} 次：{kinds:?}。按字节看文字的 {by_byte} 个、自己定义了类型的 {typed} 个、用了缓冲区的 {holding} 个、有函数调用自己的 {calling} 个、借缓冲区或者往外写的 {passing} 个（缓冲区印在结果后面的 {listed} 个）；一个探针里用了 0 到 5 样的各有 {together:?} 个");
        assert!(built > count / 4 && kinds[&0] > count && kinds[&1] > 0, "{built} {kinds:?}");
        assert!(count < 100 || (five_each.iter().all(|n| *n > count / 100) && listed > count / 100), "{five_each:?} {listed}");
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// 要的栈比系统给的那一块还多的探针（S27）：程序自己带一块栈，一进来就换过去。
    /// 帧有 48 MB 的、调用自己一层层压下去有 5 MB 多的、从标准输入读的，都真的跑，和解释器说的一样。
    #[test]
    #[ignore]
    fn a_program_that_needs_more_stack_brings_its_own() {
        chitin::stack::with_stack(chitin_run::MOST_STACK, own_stacks).unwrap();
    }

    fn own_stacks() {
        use std::io::Write;
        use std::process::Stdio;
        let dir = scratch("stack");
        for source in [WIDE_FRAME, DEEP_STACK, WIDE_ROWS] {
            let a = admit(source).unwrap();
            let native = compile(&a).unwrap();
            let exe = written(&dir, &native);
            // 多出来的那一段：能读能写、不能执行，文件里不占地方，顶在说好的地方；比探针要的栈大、大不出三页。
            let seen = String::from_utf8(run(Command::new("readelf").arg("-lW").arg(&exe)).stdout).unwrap();
            let loads: Vec<Vec<&str>> = seen.lines().filter(|l| l.trim_start().starts_with("LOAD")).map(|l| l.split_whitespace().collect()).collect();
            let number = |text: &str| u64::from_str_radix(text.trim_start_matches("0x"), 16).unwrap();
            // 往外写的另有放缓冲区的那一段，排在栈的前面。
            assert_eq!(loads.len(), 2 + usize::from(!native.outs.is_empty()), "{seen}");
            let stack = loads.last().unwrap();
            let (at, in_file, size) = (number(stack[2]), number(stack[4]), number(stack[5]));
            assert!(stack[6] == "RW" && in_file == 0 && at + size == 0x4800_0000 && size > native.stack && size < native.stack + 3 * 4096, "{seen}");
            for given in ["", "a", "abc", "一二三", "a, b ,c", " 一 ,,二,x,y,z", &"x".repeat(40), &"x".repeat(41)] {
                let (want, status) = match fill_on_this_stack(&a, &[given], None).0 {
                    Ok(made) => (printed(&native, &made), 0),
                    Err(Stop::InputTooLong) => (b"TooLong\n".to_vec(), 1),
                    Err(stop) => panic!("不该停：{stop:?}\n{source}"),
                };
                let got = run(Command::new(&exe).arg(given));
                assert_eq!((String::from_utf8_lossy(&got.stdout), got.status.code()), (String::from_utf8_lossy(&want), Some(status)), "{given}\n{source}");
                assert!(got.stderr.is_empty());
            }
            // 用法是在换栈之前说的。
            assert_eq!(run(&mut Command::new(&exe)).status.code(), Some(64));
        }
        // 从标准输入读的那一种：读写用的那一块和栈各是一段。
        let a = admit(WIDE_FILTER).unwrap();
        let native = compile(&a).unwrap();
        let exe = written(&dir, &native);
        let seen = String::from_utf8(run(Command::new("readelf").arg("-lW").arg(&exe)).stdout).unwrap();
        assert!(seen.lines().filter(|l| l.trim_start().starts_with("LOAD")).count() == 3 && seen.contains("There are 4 program headers"), "{seen}");
        for given in [String::new(), "a".into(), "一二三\n".repeat(100), "x".repeat(1 << 16), "x".repeat((1 << 16) + 1)] {
            let mut child = Command::new(&exe).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
            let (mut stdin, bytes) = (child.stdin.take().unwrap(), given.clone().into_bytes());
            let feeder = std::thread::spawn(move || _ = stdin.write_all(&bytes));
            let out = child.wait_with_output().unwrap();
            feeder.join().unwrap();
            let want = match fill_on_this_stack(&a, &[&given], None).0 {
                Ok((d, outs)) => {
                    let [Filled::Bytes(bytes)] = &outs[..] else { panic!() };
                    let mut line = Vec::new();
                    shown(&d, &native.ret, &mut line);
                    line.push(b'\n');
                    (Some(0), bytes.clone(), line)
                }
                Err(Stop::InputTooLong) => (Some(1), Vec::new(), b"TooLong\n".to_vec()),
                Err(stop) => panic!("{stop:?}"),
            };
            assert!((out.status.code(), &out.stdout, &out.stderr) == (want.0, &want.1, &want.2), "{} 个字节：{:?} {}", given.len(), out.status.code(), String::from_utf8_lossy(&out.stderr));
        }
        assert_eq!(run(Command::new(&exe).arg("x").stdin(Stdio::null())).status.code(), Some(64));
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// 从标准输入读、往标准输出写的那一种（S26）：切词的样例自己成了一个程序，把样例的源程序一个个喂给它，
    /// 写出来的字节和解释器交出来的一个不差；不是 UTF-8 的、太长的、写不出去的各有各的说法。
    #[test]
    #[ignore]
    fn a_probe_that_writes_bytes_becomes_a_filter() {
        use std::io::Write;
        use std::process::Stdio;
        let dir = scratch("filter");
        let build = |source: &str| {
            let a = admit(source).unwrap();
            let native = compile(&a).unwrap();
            let exe = dir.join(&native.name);
            std::fs::write(&exe, executable(&native).unwrap()).unwrap();
            std::fs::set_permissions(&exe, std::fs::Permissions::from_mode(0o755)).unwrap();
            (a, exe)
        };
        let feed = |exe: &std::path::Path, given: &[u8]| {
            let mut child = Command::new(exe).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
            let (mut stdin, given) = (child.stdin.take().unwrap(), given.to_vec());
            // 太长的它读到一半就不读了：写不进去不算错。
            let feeder = std::thread::spawn(move || _ = stdin.write_all(&given));
            let out = child.wait_with_output().unwrap();
            feeder.join().unwrap();
            (out.status.code(), out.stdout, String::from_utf8_lossy(&out.stderr).into_owned())
        };
        let (a, exe) = build(EXAMPLES.iter().find(|text| text.contains("probe tokens(")).unwrap());
        // 三段：机器码能读能执行；读写用的那一块不能执行，文件里不占地方；栈不能执行。
        let seen = String::from_utf8(run(Command::new("readelf").arg("-lW").arg(&exe)).stdout).unwrap();
        let loads: Vec<&str> = seen.lines().filter(|l| l.trim_start().starts_with("LOAD")).collect();
        assert!(loads.len() == 2 && loads[0].contains(" R E ") && loads[1].contains(" RW ") && loads[1].contains(" 0x000000 ") && seen.contains("There are 3 program headers"), "{seen}");
        let mut kinds = BTreeMap::<i32, u64>::new();
        let mut check = |text: &str| {
            let (status, out, said) = feed(&exe, text.as_bytes());
            let want = match fill_on_this_stack(&a, &[text], None).0 {
                Ok((d, outs)) => {
                    let [Filled::Bytes(bytes)] = &outs[..] else { panic!() };
                    let mut line = Vec::new();
                    shown(&d, &a.program().ret, &mut line);
                    line.push(b'\n');
                    let line = String::from_utf8(line).unwrap();
                    // 给出 Err 的：标准输出上什么也没有。
                    if matches!(d, Datum::Err(_)) { (Some(3), Vec::new(), line) } else { (Some(0), bytes.clone(), line) }
                }
                Err(Stop::InputTooLong) => (Some(1), Vec::new(), "TooLong\n".to_string()),
                Err(stop) => panic!("{stop:?}"),
            };
            assert!((status, &out, &said) == (want.0, &want.1, &want.2), "{status:?} {said} {want:?}", want = (want.0, &want.2));
            *kinds.entry(status.unwrap()).or_default() += 1;
        };
        for text in EXAMPLES {
            check(text);
            for n in [1, 7, 100, 333] {
                check(&text[..(0..=n).rev().find(|n| text.is_char_boundary(*n)).unwrap()]);
            }
        }
        for text in ["", "a", "一", "\"", "\0"] {
            check(text);
        }
        check(&";".repeat(1 << 16));
        check(&"x".repeat((1 << 16) + 1));
        check(&"x".repeat(1 << 20));
        println!("切词的程序：{kinds:?}");
        assert!([0, 1, 3].iter().all(|k| kinds[k] > 1), "{kinds:?}");
        // 命令行上给了东西：说用法。写不出去：以 74 结束。
        let got = run(Command::new(&exe).arg("x").stdin(Stdio::null()));
        assert!(got.status.code() == Some(64) && got.stdout.is_empty() && String::from_utf8_lossy(&got.stderr).starts_with("用法：tokens < "), "{got:?}");
        std::fs::write(dir.join("in"), "a b").unwrap();
        let full = Command::new(&exe).stdin(std::fs::File::open(dir.join("in")).unwrap()).stdout(std::fs::OpenOptions::new().write(true).open("/dev/full").unwrap()).status().unwrap();
        assert_eq!(full.code(), Some(74));
        // 一次只写出去一截（文件最大多少，用 `ulimit` 限着）：要接着写剩下的，不能当成写完了——接着写就碰到了头，74。
        std::fs::write(dir.join("in"), "a\n".repeat(1000)).unwrap();
        let line = format!("trap '' XFSZ; ulimit -f 1; exec {} < {} > {}", exe.display(), dir.join("in").display(), dir.join("part").display());
        assert_eq!(Command::new("sh").arg("-c").arg(line).status().unwrap().code(), Some(74));
        assert!([512, 1024].contains(&std::fs::metadata(dir.join("part")).unwrap().len()));
        // 读不了（给它一个目录）也是 74。
        assert_eq!(Command::new(&exe).stdin(std::fs::File::open(&dir).unwrap()).stdout(Stdio::null()).status().unwrap().code(), Some(74));

        // 给出 None 的和给出 Err 的一样：标准输出上什么也没有。不是这两样的，写了多少交多少。
        let (_, half) = build("probe half(p: Str max 9, out: &mut [Byte; max 9]) -> Option<Bool> budget steps 1 total { for i in 0..p.len() { if out.len() < 9 { out.push(p[i]); } if p[i] == b'!' { return None; } } Some(out.len() > 3) }");
        assert_eq!(feed(&half, b"abcd"), (Some(0), b"abcd".to_vec(), "Some(true)\n".to_string()));
        assert_eq!(feed(&half, b"abc!d"), (Some(3), Vec::new(), "None\n".to_string()));
        assert_eq!(feed(&half, b""), (Some(0), Vec::new(), "Some(false)\n".to_string()));

        // 没有结果的那一种：跳过几丁造一个会往满了的缓冲区里加的。标准输出上什么也没有，以 2 结束。
        let program = wye_types::check_source("probe spills(p: Str max 40, out: &mut [Byte; max 4]) -> Int budget steps 1 total { for i in 0..p.len() { out.push(p[i]); } out.len() }").unwrap();
        let spills = dir.join("spills");
        std::fs::write(&spills, executable(&compile_typed(&program).unwrap()).unwrap()).unwrap();
        std::fs::set_permissions(&spills, std::fs::Permissions::from_mode(0o755)).unwrap();
        assert_eq!(feed(&spills, b"abcd"), (Some(0), b"abcd".to_vec(), "4\n".to_string()));
        assert_eq!(feed(&spills, b"abcde"), (Some(2), Vec::new(), "Broken\n".to_string()));

        // 是不是 UTF-8，和 Rust 说的一样。原样写回去的那个探针，拿各种难对付的字节去喂。
        let (_, echo) = build("probe echo(p: Str max 100, out: &mut [Byte; max 100]) -> Int budget steps 1 total { for i in 0..p.len() { if out.len() < 100 { out.push(p[i]); } } out.len() }");
        let mut rng = Rng(0x26_f11e);
        let mut cases: Vec<Vec<u8>> = Vec::new();
        let edges = [0x00u8, 0x7F, 0x80, 0x8F, 0x90, 0x9F, 0xA0, 0xBF, 0xC0, 0xFF];
        for first in (0x7E..=0xFFu8).filter(|b| [0x7E, 0x7F, 0x80, 0xBF, 0xC0, 0xC1, 0xC2, 0xDF, 0xE0, 0xE1, 0xEC, 0xED, 0xEE, 0xEF, 0xF0, 0xF1, 0xF3, 0xF4, 0xF5, 0xF8, 0xFF].contains(b)) {
            cases.push(vec![first]);
            for second in edges {
                for tail in [&[][..], &[0x80], &[0xBF, 0x80], &[0x80, 0x7F], &[0xC0, 0x80], &[0x80, 0xC0], b"a", &[0x80, b'a'], &[0x80, 0x80, 0x80]] {
                    cases.push([&[first, second][..], tail].concat());
                }
            }
        }
        for _ in 0..1500 {
            let mut bytes = text(&mut rng, 60).into_bytes();
            for _ in 0..rng.below(3) {
                if !bytes.is_empty() {
                    let at = rng.below(bytes.len());
                    bytes[at] = [0x80, 0xBF, 0xE4, 0xF0, 0xC3, 0x41, 0xFF][rng.below(7)];
                }
            }
            cases.push(bytes);
        }
        let mut good = 0;
        for bytes in &cases {
            let want = match std::str::from_utf8(bytes) {
                Ok(_) => (Some(0), bytes.clone(), format!("{}\n", bytes.len())),
                Err(_) => (Some(65), Vec::new(), "NotUtf8\n".to_string()),
            };
            good += usize::from(want.0 == Some(0));
            assert_eq!(feed(&echo, bytes), want, "{bytes:02x?}");
        }
        println!("看是不是 UTF-8：{} 段，{good} 段是", cases.len());
        assert!(good > 500 && cases.len() - good > 500);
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

    /// 用了公理的探针：外面的函数也是别人写的（还是一段汇编），照说好的约定收两个地址。
    /// 两个都先看一眼栈有没有对齐——没有就以 77 结束。
    const OUTSIDE: &str = r#"
    .intel_syntax noprefix
    .globl _start
    .globl wye_axiom_host_bits
    .globl wye_axiom_url_host
    .text
# 交出给它的那段文字的字节数。
wye_axiom_host_bits:
    lea rax, [rsp + 8]
    test al, 15
    jnz crooked
    mov rax, [rdi + 8]
    mov [rsi], rax
    ret
# 交出 Some(给它的那段文字里从第 7 个字节起的 4 个字节)。
wye_axiom_url_host:
    lea rax, [rsp + 8]
    test al, 15
    jnz crooked
    mov rax, [rdi]
    add rax, 7
    mov qword ptr [rsi], 1
    mov [rsi + 8], rax
    mov qword ptr [rsi + 16], 4
    ret
crooked:
    mov edi, 77
    mov eax, 60
    syscall
_start:
    lea rdi, [rip + allow]
    lea rsi, [rip + out]
    call wye_allow_line
    test rax, rax
    jne bad
    lea rbx, [rip + out]
    cmp qword ptr [rbx], 1
    jne bad
    mov r12, [rbx + 8]
    lea rdi, [rip + proxy]
    lea rsi, [rip + out]
    call wye_proxy_pass_line
    test rax, rax
    jne bad
    cmp qword ptr [rbx], 1
    jne bad
    # 主机位的个数，加上主机名的字节数的十倍，加上主机名的头一个字节。
    mov rdi, [rbx + 16]
    imul rdi, rdi, 10
    add rdi, r12
    mov rax, [rbx + 8]
    movzx rax, byte ptr [rax]
    add rdi, rax
    mov eax, 60
    syscall
bad:
    mov edi, 99
    mov eax, 60
    syscall
    .data
line1:
    .ascii "allow 203.0.113.0/24;"
line2:
    .ascii "proxy_pass http://blue:8080/;"
allow:
    .quad line1, 21
proxy:
    .quad line2, 29
out:
    .space 64
    .section .note.GNU-stack,"",@progbits
"#;

    #[test]
    #[ignore]
    fn the_object_file_asks_the_linker_for_the_outside_functions() {
        let dir = scratch("outside");
        let probes: Vec<_> = [EXAMPLES[0], EXAMPLES[4], EXAMPLES[3]].iter().map(|text| compile(&admit(text).unwrap()).unwrap()).collect();
        assert_eq!([probes[0].name.as_str(), probes[1].name.as_str(), probes[2].name.as_str()], ["allow_line", "proxy_pass_line", "passwd_line"]);
        std::fs::write(dir.join("probes.o"), object(&probes).unwrap()).unwrap();
        std::fs::write(dir.join("outside.s"), OUTSIDE).unwrap();
        let tool = |name: &str, args: &[&str]| {
            let out = run(Command::new(name).args(args).current_dir(&dir));
            let said = String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
            assert!(out.status.success(), "{name}：{said}");
            said
        };
        // 外面的两个函数是“要别人给”的符号；要填的地方一处一行，写的是“调用这个函数”。
        let symbols = tool("readelf", &["-sW", "probes.o"]);
        for name in ["wye_axiom_host_bits", "wye_axiom_url_host"] {
            let row: Vec<&str> = symbols.lines().find(|l| l.ends_with(name)).unwrap_or_else(|| panic!("{symbols}")).split_whitespace().collect();
            assert_eq!(row[1..7], ["0000000000000000", "0", "NOTYPE", "GLOBAL", "DEFAULT", "UND"], "{symbols}");
        }
        let fills = tool("readelf", &["-rW", "probes.o"]);
        let sites: usize = probes.iter().flat_map(|p| &p.outside).map(|c| c.sites.len()).sum();
        assert!(sites == 2 && fills.contains("'.rela.text' at offset") && fills.contains("contains 2 entries"), "{fills}");
        assert!(fills.contains("R_X86_64_PLT32") && fills.contains("wye_axiom_host_bits - 4") && fills.contains("wye_axiom_url_host - 4"), "{fills}");
        // 少了外面的函数接不起来，链接器会说缺的是哪一个。
        assert_eq!(tool("as", &["--64", "outside.s", "-o", "outside.o"]), "");
        let alone = run(Command::new("ld").args(["-o", "alone", "probes.o"]).current_dir(&dir));
        assert!(!alone.status.success() && String::from_utf8_lossy(&alone.stderr).contains("wye_axiom_host_bits"), "{alone:?}");
        // 接上以后：21 个字节里地址那一段是 14 个字节，主机名 blue 是 4 个字节，b 是 98。
        assert_eq!(tool("ld", &["-o", "linked", "outside.o", "probes.o"]), "");
        assert_eq!(run(&mut Command::new(dir.join("linked"))).status.code(), Some(14 + 40 + 98));
        std::fs::remove_dir_all(dir).unwrap();
    }
}
