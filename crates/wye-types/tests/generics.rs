//! 泛型函数：`fn or<T>(x: Option<T>, fallback: T) -> T { … }`。
//!
//! 泛型只存在于类型检查之前：调用的地方用到哪几种类型，函数就照着各出一份，出来的每一份都是普通的函数。
//! 后面几层、程序包、几丁、节点都不知道有过泛型。所以这里要钉住的是三件事：
//! 出来的和照着每种类型手写一遍的一样；类型参数的值在函数里只能原样传来传去；类型参数是哪一种只从给的参数看。
//!
//! 约束只有一种：`<T: Eq>`。写了它，这种值在函数里可以用 `==`、`!=` 比，调用的地方给的只能是 Int、Str、Bool。
//! 它也只存在于类型检查之前：出来的每一份里比的就是那一种类型的两个值。

use wye_core::ir::{Need, Program};
use wye_core::{pack, print};
use wye_syntax::{parse_module, Diag, Found, Sources};
use wye_types::{check_module, check_source, check_sources};

const OR: &str = "fn or<T>(x: Option<T>, fallback: T) -> T { match x { Some(v) => v, None => fallback } }";
const KEEP: &str = "fn keep<T>(x: T) -> T { x }";
const IS: &str = "fn is<T: Eq>(found: Option<T>, wanted: T) -> Bool { match found { Some(value) => value == wanted, None => false } }";

/// 前面带着几个函数的一项检查。
fn with(fns: &str, stmts: &str) -> String {
    format!("{fns} check t() -> Finding budget steps 1000, bytes 1K total {{ {stmts} Finding::pass() }}")
}

fn ok(fns: &str, stmts: &str) -> Program {
    check_source(&with(fns, stmts)).unwrap_or_else(|d| panic!("{fns} / {stmts}: {} / {:?}", d.msg, d.hint))
}

fn no(fns: &str, stmts: &str) -> Diag {
    check_source(&with(fns, stmts)).expect_err(stmts)
}

fn names(p: &Program) -> Vec<&str> {
    p.funcs.iter().map(|f| f.name.as_str()).collect()
}

fn lib<'a>(files: &'a [(&'a str, &'a str)]) -> impl Fn(&str) -> Option<Found> + Sync + 'a {
    move |name| files.iter().find(|(n, _)| *n == name).map(|(n, text)| Found { file: format!("{n}.wye"), text: text.to_string() })
}

/// 用到几种类型出几份：同一种只出一份，名字里带着是哪一种。
#[test]
fn one_copy_for_each_type_it_is_used_at() {
    let program = ok(OR, "let a: Option<Int> = None; let b: Option<Str> = None; if or(a, 1) > or(a, 2) { } if or(b, \"x\") == \"y\" { }");
    assert_eq!(names(&program), ["or<Int>", "or<Str>"]);
    // 有函数的程序是版本 1：和泛型没有关系，出来的就是普通的函数。
    assert_eq!(program.version(), 1);
    let text = print::program(&program).compact();
    assert!(text.contains("(fn #0 or<Int> (params $2 $3) Int (block Int (value (match Int $2 (arm (Some $4) $4) (arm None $3)))))"), "{text}");
    assert!(text.contains("(fn #1 or<Str> (params $5 $6) Str (block Str (value (match Str $5 (arm (Some $7) $7) (arm None $6)))))"), "{text}");
    assert!(text.contains("(> (invoke #0 $0 1) (invoke #0 $0 2))") && text.contains("(invoke #1 $1 \"x\")"), "{text}");
    // 类型参数可以有好几个，各定各的；装着别的东西的类型也行。
    let program = ok("fn swap<A, B>(pair: (A, B)) -> (B, A) { let (a, b) = pair; (b, a) }", "let (s, n) = swap((1, \"x\")); if n > 0 && s.is_empty() { } let (_, _) = swap((Some(true), (1, 2)));");
    assert_eq!(names(&program), ["swap<Int, Str>", "swap<Option<Bool>, (Int, Int)>"]);
    assert!(!program.locals.iter().any(|l| l.ty.has_param()) && !program.funcs.iter().any(|f| f.ret.has_param()));
}

/// 样例 18：`or<T>` 用在文字和数字上。出来的两份排在 `or` 原来的位置上，先用到的在前；
/// 把它换成手写的两个函数，打出来的包一个字节不差，而且还是只带函数的那个版本。
#[test]
fn the_example_is_the_same_as_written_out_by_hand() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/18_password_hash_and_min_days.wye");
    let text = std::fs::read_to_string(path).unwrap().replace("\r\n", "\n");
    let generic = check_source(&text).unwrap();
    assert_eq!(names(&generic), ["or<Str>", "or<Int>", "value_of", "number_of"]);
    let written = "fn or<T>(found: Option<T>, fallback: T) -> T {\n    match found {\n        Some(value) => value,\n        None => fallback,\n    }\n}\n";
    let one = |name: &str, ty: &str| written.replace("or<T>", name).replace('T', ty);
    assert!(text.contains(written));
    let by_hand = text.replace(written, &format!("{}{}", one("or_text", "Str"), one("or_number", "Int"))).replace("method = or(", "method = or_text(").replace("min_days = or(", "min_days = or_number(");
    let by_hand = check_source(&by_hand).unwrap_or_else(|d| panic!("{}", d.msg));
    assert_eq!(names(&by_hand), ["or_text", "or_number", "value_of", "number_of"]);
    let (a, b) = (pack::encode(&generic).unwrap(), pack::encode(&by_hand).unwrap());
    assert!(a == b && a.starts_with(b"WYE\0\x01"));
}

/// 出来的那几份，和照着每种类型手写一遍的一个字节不差。
#[test]
fn the_same_as_written_out_by_hand() {
    let body = |or_int: &str, or_str: &str, both: &str| {
        format!(
            "let Ok(text) = fs::read(\"/etc/login.defs\", max: 1K) else {{ return Finding::skipped(\"读不到\"); }};
             let mut days: Option<Int> = None; let mut method: Option<Str> = None;
             for line in text.lines() {{
                 match line.strip_prefix(\"PASS_MIN_DAYS\") {{ Some(rest) => {{ days = rest.trim().parse_int(); }} None => {{}} }}
                 match line.strip_prefix(\"ENCRYPT_METHOD\") {{ Some(rest) => {{ method = Some(rest.trim()); }} None => {{}} }}
             }}
             let (d, m) = {both}({or_int}(days, 0), {or_str}(method, \"DES\"));
             if d < 1 || m == \"DES\" {{ return Finding::hit(\"弱\"); }}"
        )
    };
    let head = |fns: &str, stmts: &str| format!("check t() -> Finding reads \"/etc/login.defs\" budget steps 100_000, bytes 1K total {{ {stmts} Finding::pass() }} {fns}");
    let generic = check_source(&head(&format!("{OR} fn both<A, B>(a: A, b: B) -> (A, B) {{ (a, b) }}"), &body("or", "or", "both"))).unwrap();
    let by_hand = check_source(&head(
        "fn or_int(x: Option<Int>, fallback: Int) -> Int { match x { Some(v) => v, None => fallback } }
         fn or_str(x: Option<Str>, fallback: Str) -> Str { match x { Some(v) => v, None => fallback } }
         fn both(a: Int, b: Str) -> (Int, Str) { (a, b) }",
        &body("or_int", "or_str", "both"),
    ))
    .unwrap();
    assert_eq!(names(&generic), ["or<Int>", "or<Str>", "both<Int, Str>"]);
    assert_eq!(names(&by_hand), ["or_int", "or_str", "both"]);
    assert_eq!(generic.locals, by_hand.locals);
    // 名字不进程序包：两个包一个字节不差，节点分不出哪个是泛型写的。
    let (a, b) = (pack::encode(&generic).unwrap(), pack::encode(&by_hand).unwrap());
    assert!(a == b && a.starts_with(b"WYE\0\x01"));
}

/// 类型参数是哪一种，只从给的参数看：从左到右，先见到的定下来，后面的照着它。不反过来猜。
#[test]
fn type_arguments_come_from_the_arguments() {
    // 第一个参数定了 T，第二个参数里的 `None` 就知道是哪一种了。
    assert_eq!(names(&ok("fn pick<T>(a: T, b: T) -> T { let _ = b; a }", "match pick(Some(5), None) { Some(n) if n > 0 => {} _ => {} }")), ["pick<Option<Int>>"]);
    // 反过来不行：头一个 `None` 的时候还不知道。
    let d = no(OR, "if or(None, 5) > 0 { }");
    assert!(d.msg.contains("看不出这个 None 是哪一种"), "{}", d.msg);
    // 定下来以后对不上的，说的是定下来的那一种。
    assert_eq!(no("fn pick<T>(a: T, b: T) -> T { let _ = b; a }", "if pick(1, \"a\") > 0 { }").msg, "`pick` 的参数 `b` 要的是 Int，这里是 Str");
    // 形状对不上，类型参数定不下来：说的是写在函数上的那个类型。
    let d = no(OR, "if or(5, 5) > 0 { }");
    assert_eq!(d.msg, "`or` 的参数 `x` 要的是 Option<T>，这里是 Int");
    assert!(d.hint.unwrap().contains("or(x: Option<T>, fallback: T)"));
    // 类型参数只能是数据：结论、一串值、数组、系统里的东西都不行。
    for (arg, what) in [("Finding::pass()", "Finding"), ("\"a b\".split(\" \")", "Seq<Str>"), ("[1, 2]", "[Int; max 2]"), ("fs::exists(\"/a\")", "Bool")] {
        let text = format!("{KEEP} check t() -> Finding stats \"/a\" budget steps 100, bytes 64 total {{ let x = keep({arg}); let _ = x; Finding::pass() }}");
        match check_source(&text) {
            Ok(program) => assert_eq!((what, names(&program)), ("Bool", vec!["keep<Bool>"])),
            Err(d) => assert_eq!(d.msg, format!("`keep` 的类型参数 T 要的是数据，这里给的是 {what}")),
        }
    }
    // 每个类型参数都要在参数的类型里出现，不然调用的地方看不出它是哪一种。
    assert!(no("fn none<T>(n: Int) -> Option<T> { if n > 0 { } None }", "match none(1) { Some(n) if n > 0 => {} _ => {} }").msg.contains("类型参数 `T` 没有出现在参数的类型里"));
    // 交出来的类型是照着定下来的类型算的；太大了就在调用的地方拒。
    assert!(no("fn dup<T>(x: T) -> (T, T) { let y = x; (y, y) }", "let (_, _) = dup(dup(dup(dup(dup(dup(dup(dup(dup(1)))))))));").msg.contains("类型太大了"));
}

/// 类型参数的值在函数里只能原样传来传去：不知道它是哪一种，所以什么都不能对它做。
#[test]
fn a_value_of_a_type_parameter_can_only_be_passed_around() {
    let define = |body: &str, ret: &str| format!("fn f<T>(x: T, y: T) -> {ret} {{ {body} }}");
    // 接住、交出去、放进 Option、元组、数组里、从里面取出来、交给别的泛型函数：都行。
    for (body, ret) in [
        ("let _ = y; x", "T"),
        ("let z = (x, y); let (a, _) = z; a", "T"),
        ("match Some(x) { Some(v) => v, None => y }", "T"),
        ("let both = [x, y]; both[1]", "T"),
        ("let both = [x, y]; let mut last = x; for v in both { last = v; } last", "T"),
        ("if true { x } else { y }", "T"),
        ("let z: Option<T> = None; match z { Some(v) => (v, x), None => (y, x) }", "(T, T)"),
        ("let _ = y; or(Some(x), x)", "T"),
        ("let _ = y; return x;", "T"),
    ] {
        let fns = format!("{} {OR}", define(body, ret));
        check_source(&format!("{fns} check t() -> Finding budget steps 1000, bytes 1K total {{ let a = f(1, 2); let b = f(\"a\", \"b\"); let _ = (a, b); let c: Option<Int> = None; if or(c, 1) > 0 {{ }} Finding::pass() }}")).unwrap_or_else(|d| panic!("{body}: {} / {:?}", d.msg, d.hint));
    }
    // 运算、比较、方法、字段、拆开、当条件、当下标、拿它去走：都不行，查定义的时候就拒，不等到用的时候。
    for (body, ret, said) in [
        ("x == y", "Bool", "`==` 只能比 Int、Str、Bool，这里是 T"),
        ("x != y", "Bool", "`!=` 只能比 Int、Str、Bool，这里是 T"),
        ("let _ = y; x + 1", "Int", "`+` 左边要的是 Int，这里是 T"),
        ("x < y", "Bool", "`<` 左边要的是 Int，这里是 T"),
        ("let _ = y; -x", "Int", "`-` 后面要的是 Int，这里是 T"),
        ("let _ = y; !x", "Bool", "`!` 后面要的是 Bool，这里是 T"),
        ("let _ = y; x.len()", "Int", "T 没有 `.len()` 这个方法"),
        ("let _ = y; x.trim()", "Str", "T 没有 `.trim()` 这个方法"),
        ("let _ = y; x.port", "Int", "T 没有 `.port` 这个字段"),
        ("let _ = y; match x { 1 => true, _ => false }", "Bool", "这里的值是 T，模式却是"),
        ("let _ = y; match x { Some(_) => true, _ => false }", "Bool", "这里的值是 T，模式却是"),
        ("let _ = y; let (a, _) = x; a", "T", "这里的值是 T，模式却是"),
        ("let _ = y; 0", "T", "最后要给出一个 T，这里是 Int"),
        ("let _ = y; return \"\";", "T", "return 后面要的是 T，这里是 Str"),
        ("let _ = y; let z: T = 1; z", "T", "要的是 T，这里是 Int"),
        ("let _ = y; \"a\".starts_with(x)", "Bool", "要的是 Str，这里是 T"),
    ] {
        let d = check_source(&with(&define(body, ret), "let _ = f(1, 2);")).expect_err(body);
        assert!(d.msg.contains(said), "{body}: {}", d.msg);
        assert!(d.hint.is_some_and(|h| h.contains("调用的地方才知道")), "{body}");
    }
    // 没有被哪一种类型用到的泛型函数，定义里的错照样报（这里它被调用了，但错和用的是哪一种没有关系）。
    assert!(no("fn f<T>(x: T) -> Bool { x > 0 }", "if f(1) { }").msg.contains("`>` 左边要的是 Int，这里是 T"));
    // 类型参数只在自己那个函数里有意思；别处没有这个名字。
    assert!(no(KEEP, "let n: T = keep(1); if n > 0 { }").hint.unwrap().contains("check、probe、fix 自己不带类型参数"));
    assert!(no(&format!("{KEEP} fn g(x: T) -> Int {{ let _ = x; 1 }}"), "if g(keep(1)) > 0 { }").msg.contains("不认识的类型 `T`"));
    // 两个函数各有各的 T。
    assert_eq!(names(&ok(&format!("{KEEP} {OR}"), "let a: Option<Str> = None; if keep(1) > 0 && or(a, \"\").is_empty() { }")), ["keep<Int>", "or<Str>"]);
}

/// 类型参数上写了 `: Eq`，这种值就可以比：`==` 和 `!=`，别的还是不行。
#[test]
fn an_eq_type_parameter_can_be_compared() {
    let program = ok(IS, "let a: Option<Int> = None; let b: Option<Str> = None; let c: Option<Bool> = None; if is(a, 1) || is(b, \"x\") || is(c, true) { }");
    assert_eq!(names(&program), ["is<Int>", "is<Str>", "is<Bool>"]);
    // 出来的每一份里比的是那一种类型的两个值，和手写的一样；约束没有留下一点痕迹。
    let text = print::program(&program).compact();
    assert!(text.contains("(fn #0 is<Int> (params $3 $4) Bool (block Bool (value (match Bool $3 (arm (Some $5) (== $5 $4)) (arm None false)))))"), "{text}");
    assert!(!program.locals.iter().any(|l| l.ty.has_param()));
    let by_hand = "fn is_int(found: Option<Int>, wanted: Int) -> Bool { match found { Some(value) => value == wanted, None => false } } \
        fn is_str(found: Option<Str>, wanted: Str) -> Bool { match found { Some(value) => value == wanted, None => false } } \
        fn is_bool(found: Option<Bool>, wanted: Bool) -> Bool { match found { Some(value) => value == wanted, None => false } }";
    let written = ok(by_hand, "let a: Option<Int> = None; let b: Option<Str> = None; let c: Option<Bool> = None; if is_int(a, 1) || is_str(b, \"x\") || is_bool(c, true) { }");
    assert_eq!(pack::encode(&program).unwrap(), pack::encode(&written).unwrap());
    // `!=` 也行；几个类型参数各写各的，没写的那个照旧只能传来传去。
    ok("fn pick<A: Eq, B>(a: A, b: A, yes: B, no: B) -> B { if a != b { yes } else { no } }", "if pick(1, 2, \"x\", \"y\").is_empty() { } if pick(\"a\", \"b\", 1, 2) > 0 { } if pick(true, false, true, false) { }");
    // 带契约的也一样。
    ok("fn same<T: Eq>(a: T max 4K, b: T max 4K) -> Bool { a == b }", "if same(\"a\", \"b\") && same(1, 2) { }");
    // 约束跟着传下去：自己不比、交给写着 Eq 的那一个，也算用到了。
    let program = ok("fn same<T: Eq>(a: T, b: T) -> Bool { a == b } fn differ<U: Eq>(a: U, b: U) -> Bool { !same(a, b) }", "if differ(1, 2) && differ(\"a\", \"b\") { }");
    assert_eq!(names(&program), ["same<Int>", "same<Str>", "differ<Int>", "differ<Str>"]);
    // 没有约束的类型参数，还是不能比；提示里教怎么写。
    let d = no("fn same<T>(a: T, b: T) -> Bool { a == b }", "if same(1, 2) { }");
    assert!(d.msg.contains("`==` 只能比 Int、Str、Bool，这里是 T") && d.hint.unwrap().contains("fn 名字<T: Eq>(…)"));
    // Eq 只管相等：比大小、运算、方法、拆开，照旧都不行。
    for (body, said) in [
        ("a < b || a == b", "`<` 左边要的是 Int，这里是 T"),
        ("a == b && a + 1 > 0", "`+` 左边要的是 Int，这里是 T"),
        ("a == b && a.is_empty()", "T 没有 `.is_empty()` 这个方法"),
        ("a == b && match a { 1 => true, _ => false }", "这里的值是 T，模式却是"),
        ("a == 1 && a == b", "`==` 两边要是同一种值，这里左边是 T，右边是 Int"),
        ("Some(a) == Some(b) && a == b", "`==` 只能比 Int、Str、Bool，这里是 Option<T>"),
        ("(a, b) == (b, a) && a == b", "`==` 只能比 Int、Str、Bool，这里是 (T, T)"),
    ] {
        let d = no(&format!("fn f<T: Eq>(a: T, b: T) -> Bool {{ {body} }}"), "if f(1, 2) { }");
        assert!(d.msg.contains(said), "{body}: {}", d.msg);
    }
    // 两个类型参数各有各的 Eq，也不能互相比：它们可以是不同的两种。
    assert!(no("fn f<A: Eq, B: Eq>(a: A, b: B) -> Bool { a == b }", "if f(1, 1) { }").msg.contains("两边要是同一种值，这里左边是 A，右边是 B"));
}

/// 写着 `Eq` 的类型参数只收 Int、Str、Bool：在调用的地方拒，报在把它定下来的那个参数上。
#[test]
fn an_eq_type_parameter_takes_only_what_can_be_compared() {
    for (stmts, given) in [
        ("let a: Option<Option<Int>> = None; if is(a, Some(1)) { }", "Option<Int>"),
        ("if is(Some((1, \"a\")), (1, \"a\")) { }", "(Int, Str)"),
        ("if is(Some(Some(true)), Some(true)) { }", "Option<Bool>"),
    ] {
        let d = check_source(&format!("{IS} check t() -> Finding budget steps 1000 total {{ {stmts} Finding::pass() }}")).expect_err(stmts);
        assert!(d.msg.contains(&format!("`is` 的类型参数 T 写着 Eq，要的是能用 == 比的值，这里给的是 {given}")), "{stmts}: {}", d.msg);
        assert!(d.hint.unwrap().contains("Int、Str、Bool"), "{stmts}");
    }
    // 不是数据的，先被“要的是数据”那一条拒。
    assert!(no("fn same<T: Eq>(a: T, b: T) -> Bool { a == b }", "if same(Finding::pass(), Finding::pass()) { }").msg.contains("要的是数据"));
    // 别的泛型函数把自己没有约束的类型参数交过来：查那个函数的定义时就拒，不等到用的时候。
    let d = no(&format!("{IS} fn has<U>(x: U) -> Bool {{ is(Some(x), x) }}"), "if has(1) { }");
    assert!(d.msg.contains("`is` 的类型参数 T 写着 Eq") && d.msg.contains("这里给的是 U") && d.hint.unwrap().contains("<U: Eq>"), "{}", d.msg);
    // 装着类型参数的也不行：Option<U> 不是比得了的那几种，哪怕 U 写了 Eq。
    let d = no(&format!("{IS} fn has<U: Eq>(x: U) -> Bool {{ x == x && is(Some(Some(x)), Some(x)) }}"), "if has(1) { }");
    assert!(d.msg.contains("这里给的是 Option<U>"), "{}", d.msg);
    // 写了约束却没有比过：多余的约束只会让调用的地方少了能给的类型。
    let d = no("fn keep<T: Eq>(x: T) -> T { x }", "if keep(1) > 0 { }");
    assert!(d.msg.contains("类型参数 `T` 写了 Eq，函数里却没有比过这种值") && d.hint.unwrap().contains("去掉 `: Eq`"));
    assert!(no("fn f<A: Eq, B: Eq>(a: A, b: A, c: B) -> B { if a == b { c } else { c } }", "if f(1, 2, 3) > 0 { }").msg.contains("类型参数 `B` 写了 Eq"));
}

/// 泛型函数调用泛型函数：查定义的时候只记下调用了谁；真用到哪一种，照着那一种一路出下去。
#[test]
fn generic_functions_may_call_each_other() {
    let fns = format!("fn first_or<T>(a: Option<T>, b: Option<T>, fallback: T) -> T {{ or(first(a, b), fallback) }} fn first<T>(a: Option<T>, b: Option<T>) -> Option<T> {{ match a {{ Some(v) => Some(v), None => b }} }} {OR}");
    let program = ok(&fns, "let a: Option<Int> = None; if first_or(a, Some(3), 0) > 0 { }");
    // 被调用的排在前面。
    assert_eq!(names(&program), ["first<Int>", "or<Int>", "first_or<Int>"]);
    // 里面用到的类型可以和外面的不一样：外面是 Int，里面是 (Int, Bool)。
    let program = ok(&format!("fn tag<T>(x: T) -> (T, Bool) {{ let absent: Option<(T, Bool)> = None; or(absent, (x, true)) }} {OR}"), "let (n, _) = tag(1); if n > 0 { }");
    assert_eq!(names(&program), ["or<(Int, Bool)>", "tag<Int>"]);
    // 泛型函数里用定了的类型调用别的泛型函数：那一份也是等这个函数真被用到了才出。
    let program = ok(&format!("fn f<T>(x: T) -> (T, Int) {{ (x, or(Some(1), 2)) }} {OR}"), "let (s, n) = f(\"a\"); if n > 0 && s.is_empty() { }");
    assert_eq!(names(&program), ["or<Int>", "f<Str>"]);
    // 没有递归，泛型函数也一样；而且是在出各份之前查的：每绕一圈类型大一层的那种，一份一份是出不完的。
    for (fns, said) in [
        ("fn f<T>(x: T) -> T { f(x) }", "函数 `f` 调用了自己"),
        ("fn f<T>(x: T) -> Int { f((x, x)) }", "函数 `f` 调用了自己"),
        ("fn f<T>(x: T) -> Int { g(Some(x)) } fn g<T>(x: T) -> Int { f((x, 1)) }", "绕了一圈又调用了自己"),
        ("fn f<T>(x: T) -> Int { let _ = x; g(1) } fn g(n: Int) -> Int { f(Some(n)) }", "绕了一圈又调用了自己"),
    ] {
        assert!(no(fns, "if f(1) > 0 { }").msg.contains(said), "{fns}");
    }
    // 写了没用到的，和普通函数一样被拒；只被另一个没用到的泛型函数调用，不算用到。
    assert_eq!(no(KEEP, "").msg, "函数 `keep` 没有被调用过");
    assert_eq!(no(&format!("fn outer<T>(x: T) -> T {{ keep(x) }} {KEEP}"), "").msg, "函数 `outer` 没有被调用过");
}

/// 一个程序最多 32 个函数：泛型函数每用到一种类型算一个。
#[test]
fn every_copy_counts_as_a_function() {
    // 一层套一层的 Option：33 种类型。
    let lets: String = (1..=32).map(|i| format!("let a{i} = Some(a{}); ", i - 1)).collect();
    let calls = |n: usize| (0..n).map(|i| format!("let _ = keep(a{i}); ")).collect::<String>();
    assert_eq!(names(&ok(KEEP, &format!("let a0 = 1; {lets}{} let _ = a32;", calls(32)))).len(), 32);
    let d = no(KEEP, &format!("let a0 = 1; {lets}{}", calls(33)));
    assert!(d.msg.contains("一共用到 33 个函数，最多 32 个") && d.hint.unwrap().contains("泛型函数每用到一种类型算一个"), "{}", d.msg);
}

/// 带契约的泛型函数：参数上的 `max` 先写着，用到的那一种里有文字才算数。
#[test]
fn a_contract_on_a_generic_function() {
    let need = |p: &Program, name: &str| p.funcs.iter().find(|f| f.name == name).unwrap().contract.as_ref().map(|c| c.needs.clone());
    let program = ok("fn first<T>(x: T max 4K, n: Int) -> T requires n >= 0 && n <= 9 { let _ = n; x }", "if first(1, 0) > 0 && first(\"a\", 0).is_empty() { } let (n, _) = first((1, Some(\"a\")), 0); if n > 0 { }");
    assert_eq!(need(&program, "first<Int>"), Some(vec![Need::Any, Need::Within(0, 9)]));
    assert_eq!(need(&program, "first<Str>"), Some(vec![Need::Max(4096), Need::Within(0, 9)]));
    assert_eq!(need(&program, "first<(Int, Option<Str>)>"), Some(vec![Need::Max(4096), Need::Within(0, 9)]));
    // 只写了 max、别的什么都没写：用到没有文字的类型时，那一份就是个不带契约的函数，和手写的一样。
    let program = ok("fn keep<T>(x: T max 1K) -> T { x }", "if keep(1) > 0 && keep(\"a\").is_empty() { }");
    assert_eq!((need(&program, "keep<Int>"), need(&program, "keep<Str>")), (None, Some(vec![Need::Max(1024)])));
    // 带契约而没有写 max：到了有文字的那一种才看得出来。错报在函数的参数上，带着是哪一处调用。
    let text = with("fn first<T>(x: T, n: Int) -> T requires n >= 0 { let _ = n; x }", "if first(1, 0) > 0 { } if first(\"a\", 0).is_empty() { }");
    let d = check_source(&text).unwrap_err();
    assert_eq!(d.msg, "参数 `x` 没有写最长多少字节");
    assert!(d.hint.as_ref().unwrap().contains("写成 x: T max 4K。这一次调用里它是 Str"));
    assert_eq!(&text[d.span.start as usize..d.span.end as usize], "x");
    assert_eq!(d.via.map(|v| &text[v.start as usize..v.end as usize]), Some("first"));
    assert!(text[..d.via.unwrap().start as usize].ends_with("if "), "是第二处调用");
    // 只用到没有文字的类型，就没有这回事。
    ok("fn first<T>(x: T, n: Int) -> T requires n >= 0 { let _ = n; x }", "if first(1, 0) > 0 { }");
    // 不是泛型的参数上，max 还是只能写在有文字的类型上。
    assert!(no("fn f<T>(x: T, n: Int max 4) -> T { let _ = n; x }", "if f(1, 0) > 0 { }").msg.contains("里面没有文字，不写 max"));
    // requires、ensures 还是只说 Int：类型参数不是 Int。
    assert!(no("fn f<T>(x: T) -> T requires x >= 0 { x }", "if f(1) > 0 { }").msg.contains("requires 只能限制 Int 参数，`x` 是 T"));
    assert!(no("fn f<T>(x: T) -> T ensures result >= 0 { x }", "if f(1) > 0 { }").msg.contains("ensures 现在只能写在交出 Int 的函数上，这个函数交出的是 T"));
}

const PICK: &str = "fn or<T>(x: Option<T>, fallback: T) -> T { match x { Some(v) => v, None => fallback } }
fn first<T>(a: Option<T>, b: Option<T>) -> Option<T> { match a { Some(v) => Some(v), None => b } }
fn first_or<T>(a: Option<T>, b: Option<T>, fallback: T) -> T { or(first(a, b), fallback) }
fn sure(n: Option<Int>) -> Int { or(n, 0) }";

/// 模块里的泛型函数：名字前面带着模块名；照着类型出的那一份，是在定义它的那个文件里查的。
#[test]
fn generic_functions_in_modules() {
    let main = |text: &str| check_sources(&mut Sources::new("main.wye", text), &lib(&[("pick", PICK)]));
    // 程序只引入了 first_or；它里面用到的 or、first 程序自己看不见，照样接得上。
    let program = main("use pick::{first_or}; check t() -> Finding total { let a: Option<Str> = None; if first_or(a, Some(\"b\"), \"\").is_empty() { } Finding::pass() }").unwrap();
    // 排的先后照着它们在模块里定义的先后（or、first、first_or），和手写在那里的一样。
    assert_eq!(names(&program), ["pick::or<Str>", "pick::first<Str>", "pick::first_or<Str>"]);
    // 模块自己用到的那一份（sure 里的 or<Int>）程序没用到，不带。
    let program = main("use pick::{sure}; check t() -> Finding total { if sure(None) > 0 { } Finding::pass() }").unwrap();
    assert_eq!(names(&program), ["pick::or<Int>", "pick::sure"]);
    // 程序自己也有一个 or：两个各是各的。程序自己的排在它的定义所在的位置上，也就是最前面。
    let program = main(&format!("use pick::{{sure}}; {OR} check t() -> Finding total {{ if or(Some(1), sure(None)) > 0 {{ }} Finding::pass() }}")).unwrap();
    assert_eq!(names(&program), ["or<Int>", "pick::or<Int>", "pick::sure"]);
    // 没引入的用不了。
    assert!(main("use pick::{sure}; check t() -> Finding total { if or(Some(1), sure(None)) > 0 { } Finding::pass() }").unwrap_err().hint.unwrap().contains("use pick::{or};"));

    let alone = |text: &str, others: &[(&str, &str)]| {
        let module = parse_module("m", text).unwrap();
        let mut sources = Sources::new("m.wye", text);
        let loaded = wye_syntax::modules::load(&module.uses, &mut sources, &lib(others)).unwrap();
        check_module(&module, &loaded).map(|funcs| funcs.iter().map(|f| f.name.clone()).collect::<Vec<_>>()).map_err(|d| d.msg)
    };
    // 单独查模块：模块里用到了的，带用到的那几份；没有谁用到的泛型函数，照着 Int 出一份给后面几层看。
    assert_eq!(alone(PICK, &[]).unwrap(), ["m::or<Int>", "m::first<Int>", "m::first_or<Int>", "m::sure"]);
    assert_eq!(alone("fn swap<A, B>(pair: (A, B)) -> (B, A) { let (a, b) = pair; (b, a) }", &[]).unwrap(), ["m::swap<Int, Int>"]);
    assert_eq!(alone("use pick::{or}; fn name(x: Option<Str>) -> Str { or(x, \"\") }", &[("pick", PICK)]).unwrap(), ["pick::or<Str>", "m::name"]);
    // 模块里没有被用到的泛型函数，定义有错照样拦得住。
    assert_eq!(alone("fn bad<T>(x: T) -> Bool { x == x }", &[]).unwrap_err(), "`==` 只能比 Int、Str、Bool，这里是 T");
    assert_eq!(main("use pick::{sure}; check t() -> Finding total { if sure(None) > 0 { } Finding::pass() }").map(|_| ()), Ok(()));
    let broken = format!("{PICK}\nfn bad<T>(x: T) -> Bool {{ x == x }}");
    let d = check_sources(&mut Sources::new("main.wye", "use pick::{sure}; check t() -> Finding total { if sure(None) > 0 { } Finding::pass() }"), &lib(&[("pick", &broken)])).unwrap_err();
    assert_eq!(d.msg, "`==` 只能比 Int、Str、Bool，这里是 T");
    // 引入的函数只在泛型函数里用到，也算用到了。
    assert_eq!(alone("use pick::{or}; fn name<T>(x: Option<T>, d: T) -> T { or(x, d) }", &[("pick", PICK)]).unwrap(), ["pick::or<Int>", "m::name<Int>"]);
    // 绕圈调用跨着文件、夹着泛型函数也拦得住。
    assert!(alone("use n::{g}; fn f<T>(x: T) -> Int { g(x) }", &[("n", "use m::{f}; fn g<T>(x: T) -> Int { f(Some(x)) }")]).unwrap_err().contains("绕了一圈又调用了自己"));
}

/// 出的份数有上限：一层用到两种类型，九层就是五百多份。
#[test]
fn there_is_a_limit_on_how_many_copies_are_made() {
    let chain: String = (0..9).map(|k| format!("fn a{k}<T>(x: T) -> Int {{ a{}(Some(x)) + a{}((x, 1)) }} ", k + 1, k + 1)).collect();
    let d = no(&format!("{chain} fn a9<T>(x: T) -> Int {{ let _ = x; 1 }}"), "if a0(1) > 0 { }");
    assert_eq!(d.msg, format!("泛型函数照着不同的类型一共出了 {} 份，不能再多了", wye_types::check::MAX_INSTANCES));
    // 八层是 511 份里的前 255 份加最后一层的 256 份……也超了；七层是 255 份，放得下，但超过了一个程序 32 个函数的上限。
    let chain: String = (0..7).map(|k| format!("fn a{k}<T>(x: T) -> Int {{ a{}(Some(x)) + a{}((x, 1)) }} ", k + 1, k + 1)).collect();
    let d = no(&format!("{chain} fn a7<T>(x: T) -> Int {{ let _ = x; 1 }}"), "if a0(1) > 0 { }");
    assert!(d.msg.contains("一共用到 255 个函数，最多 32 个"), "{}", d.msg);
}
