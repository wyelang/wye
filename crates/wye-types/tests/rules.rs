//! 类型检查的规则，和它产出的核心表示长什么样。

use wye_core::print;
use wye_syntax::Diag;
use wye_types::check_source;

fn source(stmts: &str) -> String {
    format!("check t() -> Finding total {{ {stmts} }}")
}

/// 程序体的核心表示（去掉最外层的 `(block Finding …)`）和变量表。
fn core(stmts: &str) -> (String, String) {
    let program = check_source(&source(stmts)).unwrap_or_else(|d| panic!("{stmts}: {} / {:?}", d.msg, d.hint));
    let body = print::block(&program.body).compact();
    let body = body.strip_prefix("(block ").and_then(|s| s.strip_suffix(')')).unwrap().to_string();
    let locals = program.locals.iter().map(|l| format!("{}{}:{}", if l.mutable { "mut " } else { "" }, l.name, l.ty)).collect::<Vec<_>>().join(" ");
    (body, locals)
}

fn err(stmts: &str) -> Diag {
    check_source(&source(stmts)).expect_err(stmts)
}

const PASS: &str = "Finding::pass()";

/// 前面带着几个函数。
fn with(fns: &str, stmts: &str) -> String {
    format!("{fns} check t() -> Finding total {{ {stmts} }}")
}

/// 核心表示里被调用的函数排在调用它的前面，变量各占一段。
#[test]
fn functions_are_laid_out_callees_first() {
    // 写的顺序是 outer、check、inner。
    let program = check_source("fn outer(a: Int) -> Int { let b = inner(a, 1); b + 1 } check t() -> Finding total { let x = outer(2); if x > 0 { } Finding::pass() } fn inner(p: Int, q: Int) -> Int { p + q }").unwrap();
    assert_eq!(program.version(), 1);
    let funcs: Vec<_> = program.funcs.iter().map(|f| (f.name.as_str(), f.params, f.locals)).collect();
    assert_eq!(funcs, [("inner", 2, 2), ("outer", 1, 2)]);
    // 变量表：check 自己的在最前面，然后每个函数一段，参数在每一段的开头。
    let locals: Vec<_> = program.locals.iter().map(|l| l.name.as_str()).collect();
    assert_eq!(locals, ["x", "p", "q", "a", "b"]);
    assert_eq!(program.starts(), Some(vec![1, 3]));
    let text = print::program(&program).compact();
    assert!(text.contains("(fn #0 inner (params $1 $2) Int (block Int (value (+ $1 $2))))"), "{text}");
    assert!(text.contains("(fn #1 outer (params $3) Int (block Int (let $4 (invoke #0 $3 1)) (value (+ $4 1))))"), "{text}");
    assert!(text.contains("(let $0 (invoke #1 2))"), "{text}");
    // 没有函数的程序还是版本 0，和以前一个字节都不差。
    assert_eq!(check_source(&source(PASS)).unwrap().version(), 0);
}

#[test]
fn functions_take_and_give_data_only() {
    let ok = |fns: &str, stmts: &str| drop(check_source(&with(fns, stmts)).unwrap_or_else(|d| panic!("{fns}: {} / {:?}", d.msg, d.hint)));
    let no = |fns: &str, stmts: &str| check_source(&with(fns, stmts)).expect_err(fns).msg;
    // 数字、布尔、文字，和它们拼成的 Option、Result、元组，进出都行；参数的类型写明了，`None` 不用再标注。
    ok(
        "fn both(a: Option<(Str, Int)>, b: Result<Str, Int>) -> (Bool, Str) { match (a, b) { (Some((s, _)), Ok(_)) => (true, s), _ => (false, \"\") } }",
        "match both(None, Err(3)) { (true, name) if name.is_empty() => {} _ => {} } Finding::pass()",
    );
    // 没有参数也行；一个函数可以调用好几次。
    ok("fn limit() -> Int { 1024 }", "if limit() > 1 && limit() < 9 { } Finding::pass()");
    // 函数和变量各有各的名字：同名不打架，带括号的是函数。
    ok("fn size(n: Int) -> Int { n }", "let size = size(1); if size > 0 { } Finding::pass()");
    // 函数里可以提前 return，交出来的得是写明的那种类型。
    ok("fn first(t: Str) -> Option<Str> { for l in t.lines() { if !l.is_empty() { return Some(l); } } None }", "match first(\"a\") { Some(_) => {} None => {} } Finding::pass()");
    assert!(no("fn first(t: Str) -> Option<Str> { if t.is_empty() { return 1; } None }", "match first(\"a\") { Some(_) => {} None => {} } Finding::pass()").contains("return 后面要的是 Option<Str>，这里是 Int"));
    // 一串值、结论、系统里的东西不能进出函数。
    assert!(no("fn count(ls: Seq<Str>) -> Int { 0 }", PASS).contains("函数的参数不能是 Seq<Str>"));
    assert!(no("fn why(e: Result<Str, FsError>) -> Int { 0 }", PASS).contains("函数的参数不能是 Result<Str, FsError>"));
    assert!(no("fn verdict() -> Finding { Finding::pass() }", PASS).contains("函数交不出 Finding"));
    assert!(no("fn lines(t: Str) -> Seq<Str> { t.lines() }", PASS).contains("函数交不出 Seq<Str>"));
    // 函数里看不到 check 的变量，也看不到别的函数的。
    assert!(no("fn peek() -> Int { secret }", "let secret = 1; if peek() > secret { } Finding::pass()").contains("没有 `secret` 这个变量"));
    assert!(no("fn a(n: Int) -> Int { n } fn b() -> Int { n }", "if a(1) > b() { } Finding::pass()").contains("没有 `n` 这个变量"));
    // 不能转着圈调用：那样就说不出它会不会停了。
    assert!(no("fn a(n: Int) -> Int { a(n) }", "if a(1) > 0 { } Finding::pass()").contains("函数 `a` 调用了自己"));
    assert!(no("fn a(n: Int) -> Int { b(n) } fn b(n: Int) -> Int { c(n) } fn c(n: Int) -> Int { a(n) }", "if a(1) > 0 { } Finding::pass()").contains("绕了一圈又调用了自己"));
    // 写了就得用上。
    assert!(no("fn spare() -> Int { 1 }", PASS).contains("函数 `spare` 没有被调用过"));
    // 调用的地方：个数、类型都要对；交回来的值和别的值一样不能丢。
    assert!(no("fn one(n: Int) -> Int { n }", "one(1); Finding::pass()").contains("算出了一个 Int，却没有用它"));
    assert!(no("fn one(n: Int) -> Int { n }", "if one() > 0 { } Finding::pass()").contains("`one` 要 1 个参数，这里给了 0 个"));
    assert!(no("fn one(n: Int) -> Int { n }", "if one(true) > 0 { } Finding::pass()").contains("`one` 的参数 `n` 要的是 Int，这里是 Bool"));
    assert!(no("fn one(n: Int) -> Int { n }", "if one(1) { } Finding::pass()").contains("Bool"));
    // 没定义过的函数：告诉他可以自己定义。
    let d = check_source(&with("", "if two(1) > 0 { } Finding::pass()")).unwrap_err();
    assert!(d.msg.contains("没有 `two` 这个函数") && d.hint.is_some_and(|h| h.contains("fn two(")), "{}", d.msg);
}

/// 把调用都展开以后，程序不能太大、也不能套得太深：预算那一层、几丁和解释器是照着展开以后的样子走的。
#[test]
fn a_program_is_as_big_as_it_is_with_every_call_expanded() {
    use wye_core::expand::{self, MAX_EXPANDED};
    let doubling = |n: usize| {
        let fns: String = (1..=n).map(|k| format!("fn f{k}() -> Int {{ f{}() + f{}() }} ", k - 1, k - 1)).collect();
        check_source(&format!("fn f0() -> Int {{ 1 }} {fns} check t() -> Finding total {{ if f{n}() == 0 {{ }} Finding::pass() }}"))
    };
    // f0 是 1 个表达式；f(k) 是“加”1 个、两个调用各 1 个，再加上两份 f(k-1)：4 × 2^k - 3。
    // 程序体：if、比较、调用、0、结论 5 个，加上一份 f(n)。
    let size = |k: u32| 4 * (1u64 << k) - 3;
    for n in [0, 1, 5, 17] {
        let program = doubling(n as usize).unwrap_or_else(|d| panic!("{n}: {}", d.msg));
        assert_eq!(expand::check(&program).map(|s| s.nodes).map_err(|e| e.1.msg), Ok(5 + size(n)), "{n}");
    }
    // f18 自己还装得下，加上程序体那 5 个就超了上限（2^20）：报在程序上。
    assert!(size(18) <= MAX_EXPANDED && size(18) + 5 > MAX_EXPANDED);
    let d = doubling(18).unwrap_err();
    assert!(d.msg.contains("展开以后太大") && !d.msg.contains("函数 `f"), "{}", d.msg);
    // f19 自己就超了：报在它上面。
    let d = doubling(19).unwrap_err();
    assert!(d.msg.contains("函数 `f19` ") && d.msg.contains("展开以后太大"), "{}", d.msg);
    // 50 个函数照样翻倍：数字不会绕回去，算的时候也不会真的去展开。
    assert!(doubling(50).unwrap_err().msg.contains("最多 32 个函数"));

    // 带契约的函数单独核对一次，调用它的地方不再走它的函数体：同样的翻倍，写到 30 层也只是几十个表达式。
    let promised = |n: usize| {
        let fns: String = (1..=n).map(|k| format!("fn f{k}() -> Int ensures result >= 1 {{ f{}() + f{}() }} ", k - 1, k - 1)).collect();
        check_source(&format!("fn f0() -> Int ensures result == 1 {{ 1 }} {fns} check t() -> Finding total {{ if f{n}() == 0 {{ }} Finding::pass() }}"))
    };
    for n in [1, 18, 19, 30] {
        let program = promised(n).unwrap_or_else(|d| panic!("{n}: {}", d.msg));
        // 程序体还是那 5 个：调用算 1 个，函数体不接进来。
        assert_eq!(expand::check(&program).map(|s| s.nodes).map_err(|e| e.1.msg), Ok(5), "{n}");
    }
    // 带契约的函数里调用不带契约的，那一个照样要展开；各个单独核对的加上程序体，合起来也有上限。
    // g 的函数体：“加”1 个、两个调用各 1 个、两份 f17，自己装得下；加上程序体那 5 个就超了。
    let fns: String = (1..=17).map(|k| format!("fn f{k}() -> Int {{ f{}() + f{}() }} ", k - 1, k - 1)).collect();
    assert!(3 + 2 * size(17) <= MAX_EXPANDED && 3 + 2 * size(17) + 5 > MAX_EXPANDED);
    let d = check_source(&format!("fn f0() -> Int {{ 1 }} {fns} fn g() -> Int ensures result >= 1 {{ f17() + f17() }} check t() -> Finding total {{ if g() == 0 {{ }} Finding::pass() }}")).unwrap_err();
    assert!(d.msg.contains("加起来太大") && d.hint.is_some_and(|h| h.contains("也写上契约")), "{}", d.msg);
}

#[test]
fn names_become_numbers_and_every_variable_has_a_type() {
    // 同名的变量各有各的编号；初值里用到的是前一个。
    let (body, locals) = core("let line = \" a \"; let line = line.trim(); if line.is_empty() { return Finding::pass(); } Finding::pass()");
    assert_eq!(locals, "line:Str line:Str");
    assert!(body.contains("(let $0 \" a \") (let $1 (call Str.trim $0))") && body.contains("(call Str.is_empty $1)"), "{body}");

    let (body, locals) = core("let mut n = 0; for l in host::listeners() { if l.port > 1024 { n += 1; } } if n > 3 { return Finding::hit(\"多\"); } Finding::pass()");
    assert_eq!(locals, "mut n:Int l:Listener");
    // x += 1 写成 x = x + 1。
    assert!(body.contains("(set $0 (+ $0 1))") && body.contains("(> (field Listener.port $1) 1024)"), "{body}");

    // 模式里取出来的每个变量都有类型。
    let (_, locals) = core("let Some((key, value)) = \"a=1\".split_once(\"=\") else { return Finding::pass(); }; let Some(n) = value.parse_int() else { return Finding::pass(); }; if key.is_empty() && n > 0 { return Finding::pass(); } Finding::pass()");
    assert_eq!(locals, "key:Str value:Str n:Int");
}

#[test]
fn calls_point_at_one_library_function_with_arguments_in_order() {
    // 带名字的参数按函数声明的顺序排好；方法的接收者是第一个参数。
    let (body, _) = core("let Ok(t) = fs::read(max: 1K, \"/etc/hosts\") else { return Finding::pass(); }; if t.contains(\"x\") { return Finding::pass(); } Finding::pass()");
    assert!(body.contains("(call fs::read \"/etc/hosts\" 1024)") && body.contains("(call Str.contains $0 \"x\")"), "{body}");
    // Seq<T>.nth 的返回类型跟着接收者走。
    let (body, locals) = core("let Some(p) = host::procs().nth(0) else { return Finding::pass(); }; if p.pid == 1 { return Finding::pass(); } Finding::pass()");
    assert_eq!(locals, "p:Proc");
    assert!(body.contains("(let-else (Some $0) (call Seq.nth (call host::procs) 0)"), "{body}");
}

#[test]
fn context_decides_what_none_and_ok_are() {
    let (body, locals) = core("let mut best: Option<Int> = None; for l in host::listeners() { best = Some(l.port); } match best { Some(p) if p < 1024 => Finding::hit(\"低端口\"), _ => Finding::pass() }");
    assert_eq!(locals, "mut best:Option<Int> l:Listener p:Int");
    assert!(body.contains("(let $0 (make None (Option Int)))") && body.contains("(set $0 (make Some (Option Int) (field Listener.port $1)))"), "{body}");
    assert!(body.contains("(match Finding $0 (arm (Some $2) (if (< $2 1024))"), "{body}");

    let (body, _) = core("let r: Result<Int, FsError> = if fs::exists(\"/etc/x\") { Ok(1) } else { Err(FsError::NotFound) }; match r { Ok(_) => Finding::pass(), Err(_) => Finding::skipped(\"没有\") }");
    assert!(body.contains("(make Ok (Result Int FsError) 1)") && body.contains("(make Err (Result Int FsError) (make FsError::NotFound FsError))"), "{body}");
    // 元组里面也一样。
    let (_, locals) = core("let pair: (Option<Int>, Str) = (None, \"a\"); let (a, b) = pair; match a { Some(_) => Finding::pass(), None => if b.is_empty() { Finding::pass() } else { Finding::hit(\"x\") } }");
    assert_eq!(locals, "pair:(Option<Int>, Str) a:Option<Int> b:Str");
    // `(T)` 只是加括号，`()` 是没有值。
    let (_, locals) = core("let n: (Int) = 1; let u: () = (); let () = u; if n > 0 { return Finding::pass(); } Finding::pass()");
    assert_eq!(locals, "n:Int u:()");

    assert!(err(&format!("let x = None; {PASS}")).msg.contains("哪一种 Option"));
    assert!(err(&format!("let x = Ok(1); {PASS}")).msg.contains("另一半"));
    assert!(err(&format!("let x: Option<Int> = Some(\"a\"); {PASS}")).msg.contains("左边写明要的是 Option<Int>，这里是 Option<Str>"));
    assert!(err(&format!("let x: Result<Int, FsError> = Ok(\"a\"); {PASS}")).msg.contains("`Ok` 里面要的是 Int"));
}

#[test]
fn blocks_ifs_and_matches_carry_their_type() {
    let (body, _) = core("if fs::exists(\"/a\") { Finding::hit(\"a\") } else if fs::exists(\"/b\") { return Finding::hit(\"b\"); } else { Finding::pass() }");
    assert_eq!(
        body,
        "Finding (value (if Finding (call fs::exists \"/a\") (block Finding (value (call Finding::hit \"a\"))) (if Finding (call fs::exists \"/b\") (block Never (return (call Finding::hit \"b\"))) (block Finding (value (call Finding::pass))))))"
    );
    // 每条路都离开了的块是 Never；整项检查也可以这样结束。
    let (body, _) = core("if fs::exists(\"/a\") { return Finding::hit(\"a\"); } else { return Finding::pass(); }");
    assert!(body.starts_with("Never (value (if Never "), "{body}");
    // 块当值用。
    let (body, locals) = core("let n = { let a = 1; a + 1 }; if n > 1 { return Finding::pass(); } Finding::pass()");
    assert_eq!(locals, "a:Int n:Int");
    assert!(body.contains("(let $1 (block Int (let $0 1) (value (+ $0 1))))"), "{body}");
    // 数字的写法。
    let (body, _) = core("let n = -1 - 0o17 * 2K; match n { -1 | 0 => Finding::pass(), _ => Finding::hit(\"x\") }");
    assert!(body.contains("(let $0 (- (neg 1) (* 15 2048)))") && body.contains("(arm (| -1 0) "), "{body}");
    assert!(err(&format!("match 1 {{ -9223372036854775809 => {PASS}, _ => {PASS} }}")).msg.contains("超出了 Int 的范围"));
    assert!(check_source(&source(&format!("match 1 {{ -9223372036854775808 => {PASS}, _ => {PASS} }}"))).is_ok());
}

#[test]
fn values_cannot_be_silently_dropped() {
    for (stmt, ty) in [("1 + 1;", "Int"), ("\"a\".trim();", "Str"), ("fs::mode(\"/etc/x\");", "Result<Int, FsError>"), ("\"7\".parse_int();", "Option<Int>"), ("host::procs();", "Seq<Proc>"), ("(1, 2);", "(Int, Int)"), ("Finding::pass();", "Finding"), ("{ 1 }", "Int")] {
        let d = err(&format!("{stmt} {PASS}"));
        assert!(d.msg.contains(&format!("算出了一个 {ty}，却没有用它")), "{stmt}: {}", d.msg);
    }
    // 没有值的语句没问题；明说不要的也没问题。
    assert!(check_source(&source(&format!("(); {{ }} let _ = fs::mode(\"/etc/x\"); let (_, _) = (1, 2); {PASS}"))).is_ok());
    // 变量拿了值就要用；只在自己的初值里出现不算，只被赋值也不算。
    assert!(err(&format!("let a = 1; let a = a + 1; {PASS}")).msg.contains("从来没有用过"));
    assert!(err(&format!("let mut a = 1; a = 2; a *= 3; {PASS}")).msg.contains("只被赋值"));
    assert!(err(&format!("for i in 0..3 {{ }} {PASS}")).msg.contains("`i` 拿到了值"));
    assert!(err(&format!("match \"7\".parse_int() {{ Some(n) => {{}} None => {{}} }} {PASS}")).msg.contains("`n` 拿到了值"));
    // 报的是最靠前的那一个。
    let d = err(&format!("let first = 1; let second = 2; {PASS}"));
    assert!(d.msg.contains("first"), "{}", d.msg);
}

#[test]
fn control_flow() {
    assert!(err("for _ in 0..3 { continue; }").msg.contains("还没有给出结论"));
    assert!(err("if fs::exists(\"/a\") { return Finding::pass(); }").msg.contains("还没有给出结论"));
    assert!(err("continue;").msg.contains("continue 只能写在 for 循环里"));
    assert!(err(&format!("for _ in 0..3 {{ break; let x = 1; }} {PASS}")).msg.contains("永远走不到"));
    assert!(err(&format!("return {PASS}; {PASS}")).msg.contains("永远走不到"));
    assert!(err(&format!("if fs::exists(\"/a\") {{ return {PASS}; }} else {{ return {PASS}; }} {PASS}")).msg.contains("永远走不到"));
    // 在循环里面的块里也能 break / continue；return 哪里都行。
    assert!(check_source(&source(&format!("for i in 0..3 {{ if i == 1 {{ continue; }} match i {{ 2 => break, _ => {{}} }} }} {PASS}"))).is_ok());
    // let … else 的 else 必须离开，三种离开的办法都算。
    assert!(check_source(&source(&format!("for l in \"a\".lines() {{ let Some(x) = l.strip_prefix(\"a\") else {{ break; }}; if x.is_empty() {{ continue; }} }} {PASS}"))).is_ok());
    assert!(err(&format!("let Some(x) = \"a\".strip_prefix(\"a\") else {{ 1 }}; if x.is_empty() {{ return {PASS}; }} {PASS}")).msg.contains("必须离开"));
    // 范围的两头都要是数字。
    assert!(err(&format!("for _ in 0..\"3\" {{ }} {PASS}")).msg.contains("范围的上界要的是 Int"));
    assert!(err(&format!("for _ in host::listeners()..3 {{ }} {PASS}")).msg.contains("范围的下界要的是 Int"));
}

#[test]
fn operators() {
    let ok = |cond: &str| check_source(&source(&format!("if {cond} {{ return {PASS}; }} {PASS}"))).is_ok();
    assert!(ok("1 + 2 * 3 - 4 / 5 % 6 > 0"));
    assert!(ok("0o644 & 0o022 | 1 != 0"));
    assert!(ok("\"a\" == \"b\" || true != false && !(1 >= 2) && -1 <= 1"));
    for (cond, want) in [
        ("1 + true > 0", "`+` 右边要的是 Int，这里是 Bool"),
        ("\"a\" < \"b\"", "`<` 左边要的是 Int，这里是 Str"),
        ("1 && true", "`&&` 左边要的是 Bool，这里是 Int"),
        ("true & false", "`&` 左边要的是 Int，这里是 Bool"),
        ("1 == true", "两边要是同一种值"),
        ("host::procs() == host::procs()", "只能比 Int、Str、Bool"),
        ("FsError::NotFound == FsError::NotFound", "只能比 Int、Str、Bool"),
        ("-\"a\" > 0", "`-` 后面要的是 Int"),
        ("\"7\".parse_int() > 3", "`>` 左边要的是 Int，这里是 Option<Int>"),
    ] {
        let d = err(&format!("if {cond} {{ return {PASS}; }} {PASS}"));
        assert!(d.msg.contains(want), "{cond}: {}", d.msg);
    }
}

/// 按字节看文字（S22）：`text[i]` 是第 i 个字节（Int），`text.len()` 是字节数（Int），`text.substr(从哪里, 几个)` 是 `Option<Str>`；
/// `b'x'` 到了这里就是一个数。被取下标的只能是不可变的文字变量——核对够不够长的时候，这个变量代表它里面文字的长度。
#[test]
fn a_text_can_be_looked_at_byte_by_byte() {
    let (body, locals) = core("let line = \"a=b\"; if line.len() > 1 && line[1] == b'=' { return Finding::pass(); } let Some(key) = line.substr(0, line.len() - 1) else { return Finding::pass(); }; if key.is_empty() { } Finding::pass()");
    assert_eq!(locals, "line:Str key:Str");
    assert!(body.contains("(> (call Str.len $0) 1)") && body.contains("(== (index $0 1) 61)"), "{body}");
    assert!(body.contains("(let-else (Some $1) (call Str.substr $0 0 (- (call Str.len $0) 1))"), "{body}");
    // 长度可以问任何一段文字；下标只能取变量的。模式里取出来的、函数的参数、循环变量都是不可变的变量。
    let ok = |stmts: &str| check_source(&source(&format!("{stmts} {PASS}"))).unwrap_or_else(|d| panic!("{stmts}: {}", d.msg));
    ok("if \"abc\".len() + \" a \".trim().len() > 3 { }");
    ok("let Some((k, v)) = \"a=b\".split_once(\"=\") else { return Finding::pass(); }; if k[0] == v[0] { }");
    ok("for part in \"a b\".split(\" \") { if part[0] > 32 { } }");
    ok("let mut s = \"a\"; s = \"b\"; if s.len() > 0 { } let Some(t) = s.substr(0, 1) else { return Finding::pass(); }; if t[0] > 0 { }");
    assert!(check_source(&with("fn first(t: Str) -> Int { t[0] }", &format!("if first(\"a\") > 0 {{ }} {PASS}"))).is_ok());
    for (stmts, want) in [
        ("let mut s = \"a\"; s = \"b\"; if s[0] > 0 { }", "`s` 是可变的变量，里面的文字不能按下标取"),
        ("if \"abc\"[0] > 0 { }", "下标只能用在变量上"),
        ("let s = \" a \"; if s.trim()[0] > 0 { }", "下标只能用在变量上"),
        ("let s = \"abc\"; if s[0] == \"a\" { }", "两边要是同一种值"),
        ("let s = \"abc\"; if s[true] > 0 { }", "下标要的是 Int，这里是 Bool"),
        ("let s = \"abc\"; if s[0][0] > 0 { }", "下标只能用在数组和文字上，这里是 Int"),
        ("let s = \"abc\"; let t: Str = s[0]; if t.is_empty() { }", "Str"),
        ("let n = 5; if n.len() > 0 { }", "Int 没有 `.len()` 这个方法"),
        ("let s = \"abc\"; if s.substr(0, 1) == \"a\" { }", "这里左边是 Option<Str>，右边是 Str"),
        ("let s = \"abc\"; let Some(t) = s.substr(0) else { return Finding::pass(); }; if t.is_empty() { }", "`.substr()` 少了参数 `len`"),
        ("let s = \"abc\"; let Some(t) = s.substr(0, 1, 2) else { return Finding::pass(); }; if t.is_empty() { }", "用不着这个参数"),
        ("let s = \"abc\"; let Some(t) = s.substr(\"0\", 1) else { return Finding::pass(); }; if t.is_empty() { }", "Int"),
        ("let s = \"abc\"; if s == b'a' { }", "两边要是同一种值"),
    ] {
        let d = err(&format!("{stmts} {PASS}"));
        assert!(d.msg.contains(want), "{stmts}: {}", d.msg);
    }
}

/// 缓冲区（S24）：放在可变变量里的数组。核心表示里是一句 `let`（右边是空的数组）、`push`、`put`；
/// 取成员、问长度和数组是同一种写法。只有探针里能有，程序包里装不下。
#[test]
fn a_buffer_is_an_array_in_a_mutable_variable() {
    let probe = |fns: &str, body: &str| check_source(&format!("{fns} probe t(line: Str max 64) -> Int budget steps 100, bytes 64 total {{ {body} }}"));
    let ok = |fns: &str, body: &str| probe(fns, body).unwrap_or_else(|d| panic!("{body}: {} / {:?}", d.msg, d.hint));
    let program = ok("", "let mut xs: [Int; max 8] = []; xs.push(line.len()); xs[0] = xs[0] + 1; xs[0] + xs.len()");
    let locals = program.locals.iter().map(|l| format!("{}{}:{}", if l.mutable { "mut " } else { "" }, l.name, l.ty)).collect::<Vec<_>>().join(" ");
    assert_eq!(locals, "line:Str mut xs:[Int; max 8]");
    assert_eq!(print::block(&program.body).compact(), "(block Int (let $1 (array)) (push $1 (call Str.len $0)) (put $1 0 (+ (index $1 0) 1)) (value (+ (index $1 0) (call Array.len $1))))");
    assert!(program.uses_buffers() && program.buffer(0).is_none());
    assert_eq!(program.buffer(1), Some((&wye_core::ty::Ty::Int, 8)));
    // 程序包里没有地方写它：探针本来就不下发。
    assert!(wye_core::pack::encode(&program).is_none());
    // 不用缓冲区的程序照旧：数组还是数组。
    let plain = ok("", "let xs = [1, 2]; xs[0] + line.len()");
    assert!(!plain.uses_buffers() && plain.buffer(1).is_none());
    // 最多 65,536 个成员；数组（不带 mut 的）还是最多 256 个。
    ok("", "let mut xs: [Str; max 65536] = []; xs.push(line); xs.len()");
    assert!(probe("", "let xs: [Str; max 257] = [line]; xs.len()").unwrap_err().msg.contains("要写 1 到 256 之间的数"));
    // 成员可以是数据里的任何一种：Option、Result、元组、自己定义的类型。
    ok("", "let mut xs: [Option<(Str, Result<Int, Bool>)>; max 4] = []; xs.push(None); xs.push(Some((line, Err(true)))); xs.len()");
    ok("struct Token { kind: Kind, text: Str } enum Kind { Word, Number(Int) }", "let mut toks: [Token; max 4] = []; toks.push(Token { kind: Kind::Word, text: line }); match toks[0].kind { Kind::Word => toks[0].text.len(), Kind::Number(n) => n }");
    // 要加的、要改成的值照成员的类型来认：`None` 不用再标注。
    ok("", "let mut xs: [Option<Int>; max 4] = []; xs.push(None); xs[0] = None; xs.len() + line.len()");
    // 函数里可以有自己的缓冲区（传不进来，交不出去）；泛型函数里成员可以是类型参数，照用到的类型各出一份。
    ok("fn count(line: Str) -> Int { let mut seen: [Str; max 4] = []; seen.push(line); seen.len() }", "count(line) + count(\"a\")");
    let generic = ok("fn later<T>(a: T, b: T) -> T { let mut both: [T; max 2] = []; both.push(a); both.push(b); both[1] }", "later(1, 2) + later(line, \"x\").len()");
    let mut buffers: Vec<String> = generic.locals.iter().filter(|l| l.is_buffer()).map(|l| l.ty.to_string()).collect();
    buffers.sort();
    assert_eq!(buffers, ["[Int; max 2]", "[Str; max 2]"]);
    // 长度可以在任何地方问：条件里、下标里、要加进去的那个值里。
    ok("", "let mut xs: [Int; max 4] = []; xs.push(xs.len()); if xs.len() > 0 && xs[xs.len() - 1] == 0 { 1 } else { line.len() }");
    // 同名的变量里外各一个：里面那个是缓冲区，外面那个不是。
    ok("", "let xs = line.len(); let n = { let mut xs: [Int; max 2] = []; xs.push(1); xs.len() }; n + xs");
    // 检查和修复里不行：它们是装进程序包、交给别的机器去跑的。
    for text in ["check t() -> Finding total { let mut xs: [Int; max 4] = []; xs.push(1); if xs.len() > 0 { } Finding::pass() }", "fn f() -> Int { let mut xs: [Int; max 4] = []; xs.push(1); xs.len() } check t() -> Finding total { if f() > 0 { } Finding::pass() }"] {
        let d = check_source(text).unwrap_err();
        assert!(d.msg == "缓冲区只能用在探针里" && d.hint.as_deref().is_some_and(|h| h.contains(".collect(max: N)")), "{} / {:?}", d.msg, d.hint);
    }
}

#[test]
fn the_parser_and_checker_survive_hostile_shapes() {
    // 很宽、很长、很啰嗦的程序：要么通过，要么报错，都要很快。
    let started = std::time::Instant::now();
    let many_lets = format!("{} {PASS}", (0..1_200).map(|i| format!("let v{i} = {i}; if v{i} > 0 {{ }}")).collect::<String>());
    assert!(check_source(&source(&many_lets)).is_ok());
    // 两千多个变量之后再回头用第一个。
    let far = format!("let first = 1; {} if first > 0 {{ }} {PASS}", (0..2_500).map(|i| format!("let v{i} = first;")).collect::<String>());
    assert!(err(&far).msg.contains("从来没有用过"));
    let many_arms = format!("match 5 {{ {} _ => {PASS} }}", (0..2_000).map(|i| format!("{i} => {PASS},")).collect::<String>());
    assert!(check_source(&source(&many_arms)).is_ok());
    let big_or = format!("match 5 {{ {} => {PASS}, _ => {PASS} }}", (0..6_000).map(|i| i.to_string()).collect::<Vec<_>>().join(" | "));
    assert!(check_source(&source(&big_or)).is_ok());
    // 8 个成员的元组套两层、最里面再是一对，一共 128 列（类型有 201 个部分，在上限以内）：查不完，明说。
    let wide = |inner: &str| format!("({})", [inner; 8].join(", "));
    let (value, pattern) = (wide(&wide("(true, true)")), wide(&wide("(true, true)")));
    // 再大一圈，类型就超过上限了：在查穷尽之前就被拒掉。
    assert!(err(&format!("match {} {{ _ => {PASS} }}", wide(&wide(&wide("true"))))).msg.contains("类型太大了"));
    let d = err(&format!("match {value} {{ {pattern} => {PASS}, }}"));
    assert!(d.msg.contains("太复杂"), "{}", d.msg);
    // 兜底的那一支在，就不用展开。
    assert!(check_source(&source(&format!("match {value} {{ {pattern} => {PASS}, _ => {PASS} }}"))).is_ok());
    assert!(started.elapsed().as_secs() < 20, "{:?}", started.elapsed());
}

/// 语法那一层不依赖核心表示，上限各写了一份：必须一样。
#[test]
fn the_input_limit_is_the_same_in_both_places() {
    assert_eq!(wye_syntax::parser::MAX_INPUT, wye_core::cost::MAX_INPUT);
    assert_eq!(wye_syntax::parser::MAX_RECUR_CALLS, wye_core::rules::MAX_RECUR_CALLS);
}

/// 契约里提到两个名字的那些条，写成“系数 × 参数 + … + 常数 ≤ 0”；只提到一个名字的还是范围。
#[test]
fn a_contract_becomes_ranges_and_relations() {
    use wye_core::ir::{Need, Rel};
    let contract = |head: &str, body: &str| {
        let text = with(&format!("fn f{head} {{ {body} }}"), &format!("if f(1, 2) == 0 {{ }} {PASS}"));
        check_source(&text).unwrap_or_else(|d| panic!("{head}: {} / {:?}", d.msg, d.hint)).funcs[0].contract.clone().unwrap()
    };
    // 一条关系：各个参数的系数（按参数的先后），结果的系数，常数。
    let shape = |rels: &[Rel]| rels.iter().map(|r| (r.terms.clone(), r.result, r.constant)).collect::<Vec<_>>();
    let requires = |cond: &str| shape(&contract(&format!("(a: Int, b: Int) -> Int requires {cond}"), "a + b - a - b").relations);
    // a <= b 是 a - b <= 0；a < b 是 a - b + 1 <= 0（都是整数）；反过来写是同一条。
    assert_eq!(requires("a <= b"), [(vec![(0, 1), (1, -1)], 0, 0)]);
    assert_eq!(requires("b >= a"), [(vec![(0, 1), (1, -1)], 0, 0)]);
    assert_eq!(requires("a < b"), [(vec![(0, 1), (1, -1)], 0, 1)]);
    assert_eq!(requires("b > a"), [(vec![(0, 1), (1, -1)], 0, 1)]);
    // 两边的数字、同一个名字都归到一起。
    assert_eq!(requires("a + 3 <= b"), [(vec![(0, 1), (1, -1)], 0, 3)]);
    assert_eq!(requires("a - b < 1"), [(vec![(0, 1), (1, -1)], 0, 0)]);
    assert_eq!(requires("a + a <= 3 * b - 5"), [(vec![(0, 2), (1, -3)], 0, 5)]);
    // 相等拆成两条。
    assert_eq!(requires("a == b"), [(vec![(0, 1), (1, -1)], 0, 0), (vec![(0, -1), (1, 1)], 0, 0)]);
    // 几条用 && 连着：照写的先后。
    assert_eq!(requires("a <= b && b <= a + 50"), [(vec![(0, 1), (1, -1)], 0, 0), (vec![(0, -1), (1, 1)], 0, -50)]);

    // 只提到一个名字的是范围，和以前一样；两样可以混着写。
    let c = contract("(a: Int, b: Int) -> Int requires a >= 0 && a <= b && b < 100 ensures result >= a && result <= 1000", "if a < b { b } else { a }");
    assert_eq!(c.needs, [Need::Within(0, i64::MAX), Need::Within(i64::MIN, 99)]);
    assert_eq!(shape(&c.relations), [(vec![(0, 1), (1, -1)], 0, 0)]);
    // 结果和参数的关系：result 的系数单独记。result >= a 是 a - result <= 0。
    assert_eq!(shape(&c.promises), [(vec![(0, 1)], -1, 0)]);
    assert_eq!(c.ensures.map(|p| (p.lo, p.hi)), Some((i64::MIN, 1000)));
    // 只写了关系的，没有范围那一项。
    let c = contract("(a: Int, b: Int) -> Int ensures result == a + b", "a + b");
    assert_eq!((c.needs.clone(), c.ensures, c.relations.len()), (vec![Need::Any, Need::Any], None, 0));
    assert_eq!(shape(&c.promises), [(vec![(0, -1), (1, -1)], 1, 0), (vec![(0, 1), (1, 1)], -1, 0)]);
}

/// 修复（S15）是另一种程序：给出的是 `Outcome`，只有它里面能动手；检查和探针照旧什么都改不了。
#[test]
fn a_fix_gives_an_outcome_and_only_a_fix_may_act() {
    use wye_core::ty::Ty;
    let fix = |body: &str| format!("fix t() -> Outcome tightens \"/etc/a\" total {{ {body} }}");
    let act = "match fs::tighten(\"/etc/a\") { Ok(Some(c)) => Outcome::done(c, \"d\"), Ok(None) => Outcome::nothing(\"n\"), Err(_) => Outcome::failed(\"f\") }";
    let program = check_source(&fix(act)).unwrap();
    assert!(program.is_fix() && !program.is_probe());
    assert_eq!((program.ret.clone(), program.version()), (Ty::Outcome, 6));
    assert_eq!(program.contract.tightens.iter().map(|g| g.path.as_str()).collect::<Vec<_>>(), ["/etc/a"]);
    // 动作交出来的是“改了没有”（改了就带着一份回执）或者为什么没改成；不接住它就是丢了一个值。
    assert_eq!(
        print::block(&program.body).compact(),
        "(block Outcome (value (match Outcome (call fs::tighten \"/etc/a\") (arm (Ok (Some $0)) (call Outcome::done $0 \"d\")) (arm (Ok None) (call Outcome::nothing \"n\")) (arm (Err _) (call Outcome::failed \"f\")))))"
    );
    assert_eq!(program.locals[0].ty, Ty::Change);
    let e = |text: String| {
        let d = check_source(&text).expect_err(&text);
        format!("{} {}", d.msg, d.hint.unwrap_or_default())
    };
    assert!(e(fix("fs::tighten(\"/etc/a\"); Outcome::nothing(\"n\")")).contains("这里算出了一个 Result<Option<Change>, FsError>，却没有用它"));
    assert!(e(fix("let c: Bool = fs::tighten(\"/etc/a\"); if c { Outcome::nothing(\"d\") } else { Outcome::nothing(\"n\") }")).contains("Result<Option<Change>, FsError>"));
    // 修复给的是修复的结论，检查给的是检查的结论，不能混。
    assert!(e(fix("Finding::pass()")).contains("修复里不能用 `Finding::pass`"));
    assert!(e(fix("let Ok(c) = fs::tighten(\"/etc/a\") else { return Outcome::failed(\"f\"); }; c")).contains("fix 最后要给出一个 Outcome，这里是 Option<Change>"));
    assert!(e("fix t() -> Finding tightens \"/etc/a\" total { Finding::pass() }".into()).contains("fix 只能返回 Outcome，这里写的是 Finding"));
    assert!(e(source("Outcome::nothing(\"n\")")).contains("只有修复里能用 `Outcome::nothing`"));
    assert!(e("check t() -> Outcome total { Outcome::nothing(\"n\") }".into()).contains("check 只能返回 Finding，这里写的是 Outcome"));
    // 检查、探针、它们的函数里都不能动手。修复自己的函数里也不能：动手交出来的是回执，回执只能在 fix 的程序体里。
    assert!(e(source("match fs::tighten(\"/etc/a\") { _ => Finding::pass() }")).contains("只有修复里能用 `fs::tighten`"));
    assert!(e(source("match fs::demote(\"/etc/a\") { _ => Finding::pass() }")).contains("只有修复里能用 `fs::demote`"));
    assert!(e("probe p(line: Str max 1) -> Bool total { match fs::tighten(\"/etc/a\") { Ok(_) => true, Err(_) => line.is_empty() } }".into()).contains("只有修复里能用 `fs::tighten`"));
    let quiet = "fn quiet(line: Str) -> Bool { match fs::tighten(\"/etc/a\") { Ok(None) => true, Ok(Some(c)) => false, Err(_) => line.is_empty() } }";
    assert!(e(with(quiet, &format!("if quiet(\"x\") {{ }} {PASS}"))).contains("只有修复里能用 `fs::tighten`"));
    assert!(e(format!("{quiet} {}", fix("if quiet(\"x\") { Outcome::nothing(\"d\") } else { Outcome::nothing(\"n\") }"))).contains("函数里不能有回执"));
    // 结论不是数据：函数交不出来，数组里装不了。回执也不是：函数收不了、交不出。
    assert!(e(format!("fn decide(c: Bool) -> Outcome {{ if c {{ Outcome::nothing(\"d\") }} else {{ Outcome::nothing(\"n\") }} }} {}", fix("decide(true)"))).contains("结论只能由 fix 自己下"));
    assert!(e(format!("fn keep(c: Change) -> Bool {{ true }} {}", fix(act))).contains("只能是数据"));
    assert!(!Ty::Outcome.is_data() && !Ty::Change.is_data() && !Ty::option(Ty::Change).is_data());
    assert!(Ty::Outcome.once() && Ty::Change.once() && Ty::result(Ty::option(Ty::Change), Ty::FsError).once() && !Ty::option(Ty::Int).once() && !Ty::Finding.once());
    // 能做的动作只有这两种；别的名字，说清楚。
    for (call, why) in [("fs::write(\"/etc/a\", \"x\")", "修复能做的动作只有 fs::tighten"), ("fs::chmod(\"/etc/a\", 0o777)", "和 fs::demote（去掉一个文件的 SUID、SGID 位）"), ("cmd::run(\"id\")", "修复不能执行命令"), ("net::post(\"http://203.0.113.9/\", \"x\")", "修复不能联网")] {
        assert!(e(fix(&format!("{call}; Outcome::nothing(\"d\")"))).contains(why), "{call}");
    }
    assert!(e(fix("Outcome::fixed(\"d\")")).contains("Outcome 里有：Outcome::done、Outcome::nothing、Outcome::failed、Outcome::reverted"));
    // 修复里照样能看：标准库里检查能用的，它都能用。
    assert!(check_source(&format!("fix t() -> Outcome stats \"/etc/a\" tightens \"/etc/a\" total {{ if !fs::exists(\"/etc/a\") {{ return Outcome::nothing(\"m\"); }} {act} }}")).is_ok());
    // 第二种动作写法一样，契约里是 demotes。
    let su = check_source(&format!("fix t() -> Outcome demotes \"/usr/bin/a\" total {{ {} }}", act.replace("fs::tighten(\"/etc/a\")", "fs::demote(\"/usr/bin/a\")"))).unwrap();
    assert_eq!((su.contract.tightens.len(), su.contract.demotes.iter().map(|g| g.path.as_str()).collect::<Vec<_>>(), su.version()), (0, vec!["/usr/bin/a"], 6));
}

/// 回执（S18）：动作真的改了才交出来，在每条路上恰好交代一次——交给“改了”，或者交给“改回去了”。
/// 两份可以并成一份。它不是数据：只能一份一份地拿在 fix 程序体里不可变的变量里。
#[test]
fn a_receipt_is_accounted_for_exactly_once_on_every_path() {
    let fix = |body: &str| format!("fix t() -> Outcome stats \"/etc/b\" tightens \"/etc/a\", \"/etc/b\" total {{ {body} }}");
    let ok = |body: &str| {
        let text = fix(body);
        check_source(&text).unwrap_or_else(|d| panic!("{text}\n{}", d.msg))
    };
    let e = |body: &str| {
        let text = fix(body);
        let d = check_source(&text).expect_err(&text);
        format!("{} {}", d.msg, d.hint.unwrap_or_default())
    };
    // 拿到回执（真的改了）以后接着写；没改、改不了的两种情况先交代掉。
    let held = |then: &str| format!("let Ok(Some(c)) = fs::tighten(\"/etc/a\") else {{ return Outcome::nothing(\"n\"); }}; {then}");
    // 留下、改回去，各是一种交代。
    ok(&held("Outcome::done(c, \"d\")"));
    ok(&held("Outcome::reverted(c, \"r\")"));
    // 各条路各交代各的：哪条路上该结束，就在那里 return 带着它的结论。
    ok(&held("if fs::exists(\"/etc/b\") { return Outcome::done(c, \"d\"); } Outcome::reverted(c, \"r\")"));
    ok(&held("if fs::exists(\"/etc/b\") { Outcome::done(c, \"d\") } else { Outcome::reverted(c, \"r\") }"));
    ok(&held("match fs::mode(\"/etc/b\") { Ok(m) if m > 0 => Outcome::done(c, \"d\"), Ok(_) => Outcome::reverted(c, \"r\"), Err(_) => Outcome::reverted(c, \"s\") }"));
    // 在循环里带着它离开可以：离开了，就没有下一轮。
    ok(&held("for i in 0..3 { if i == 1 { return Outcome::done(c, \"d\"); } } Outcome::reverted(c, \"r\")"));
    // 换个名字、过一个花括号，还是那一份。
    ok(&held("let same = c; let again = { same }; Outcome::done(again, \"d\")"));
    // 结论也只能交出去一次：算出来放在变量里，最后交出去。
    ok(&held("let outcome = Outcome::done(c, \"d\"); outcome"));
    // 包着的回执要拆开，有回执的那一支交代它。
    ok("let Ok(c) = fs::tighten(\"/etc/a\") else { return Outcome::failed(\"f\"); }; match c { Some(c) => Outcome::done(c, \"d\"), None => Outcome::nothing(\"n\") }");
    ok("let r = fs::tighten(\"/etc/a\"); match r { Ok(Some(c)) => Outcome::done(c, \"d\"), Ok(None) => Outcome::nothing(\"n\"), Err(_) => Outcome::failed(\"f\") }");
    // 两份并成一份：第二处改不了，第一处改回去。
    let two = ok(&held("match fs::tighten(\"/etc/b\") { Ok(Some(d)) => Outcome::done(c.with(d), \"都改了\"), Ok(None) => Outcome::done(c, \"d\"), Err(_) => Outcome::reverted(c, \"r\") }"));
    assert!(print::block(&two.body).compact().contains("(call Outcome::done (call Change.with $0 $1) \"都改了\")"), "{}", print::block(&two.body).compact());

    for (body, why) in [
        // 没有交代。
        (held("Outcome::nothing(\"n\")"), "回执 `c` 还没有交代，这条路就到头了"),
        (held("Outcome::failed(\"f\")"), "手里还有回执的时候不能用"),
        (held("if fs::exists(\"/etc/b\") { return Outcome::failed(\"f\"); } Outcome::done(c, \"d\")"), "从这里离开的时候，回执 `c` 还没有交代"),
        ("let r = fs::tighten(\"/etc/a\"); Outcome::nothing(\"n\")".to_string(), "`r`（Result<Option<Change>, FsError>，里面可能有回执）还没有交代"),
        // 交代了两次。
        (held("Outcome::done(c.with(c), \"d\")"), "回执 `c` 前面已经交出去了"),
        (held("let outcome = Outcome::done(c, \"d\"); if fs::exists(\"/etc/b\") { return outcome; } Outcome::reverted(c, \"r\")"), "回执 `c` 前面已经交出去了"),
        // 几条路不一样。
        (held("let outcome = if fs::exists(\"/etc/b\") { Outcome::done(c, \"d\") } else { Outcome::nothing(\"n\") }; outcome"), "回执 `c` 在这几条路上的交代不一样"),
        (held("if fs::exists(\"/etc/b\") { let outcome = Outcome::done(c, \"d\"); } Outcome::nothing(\"n\")"), "结论 `outcome` 还没有交代"),
        // 循环里：可能一轮都不走，也可能走好几轮。
        (held("for i in 0..3 { if i == 1 { let again = c; break; } } Outcome::nothing(\"n\")"), "循环里把外面的回执 `c` 交出去了"),
        ("for i in 0..3 { let Ok(c) = fs::tighten(\"/etc/a\") else { return Outcome::failed(\"f\"); }; if i == 1 { continue; } match c { Some(c) => return Outcome::done(c, \"d\"), None => {} } } Outcome::nothing(\"n\")".to_string(), "还没有交代，这一轮就到头了"),
        // 丢掉。
        ("match fs::tighten(\"/etc/a\") { Ok(_) => Outcome::nothing(\"n\"), Err(_) => Outcome::failed(\"f\") }".to_string(), "这里的值是 Option<Change>，里面可能有一份回执，不能用 `_` 丢掉"),
        ("match fs::tighten(\"/etc/a\") { Ok(Some(_)) => Outcome::nothing(\"n\"), Ok(None) => Outcome::nothing(\"m\"), Err(_) => Outcome::failed(\"f\") }".to_string(), "回执不能用 `_` 丢掉"),
        ("let _ = fs::tighten(\"/etc/a\"); Outcome::nothing(\"n\")".to_string(), "不能用 `_` 丢掉"),
        (held("let _ = Outcome::done(c, \"d\"); Outcome::nothing(\"n\")"), "结论不能用 `_` 丢掉"),
        ("let Ok(None) = fs::tighten(\"/etc/a\") else { return Outcome::failed(\"f\"); }; Outcome::nothing(\"n\")".to_string(), "这个模式对不上的时候，值里可能带着回执，else 里却拿不到它"),
        ("let Err(_) = fs::tighten(\"/etc/a\") else { return Outcome::nothing(\"n\"); }; Outcome::failed(\"f\")".to_string(), "else 里却拿不到它"),
        // 放到看不住的地方。
        ("let pair = (fs::tighten(\"/etc/a\"), 1); Outcome::nothing(\"n\")".to_string(), "回执不能放进元组"),
        ("let pair: (Option<Change>, Int) = (None, 1); Outcome::nothing(\"n\")".to_string(), "回执不能放进元组"),
        ("let mut r = fs::tighten(\"/etc/a\"); Outcome::nothing(\"n\")".to_string(), "回执不能放进可变的变量"),
        (held("let cs = [c]; Outcome::nothing(\"n\")"), ""),
        // 没有回执，说不了“改了”“改回去了”。
        ("match fs::tighten(\"/etc/a\") { Ok(Some(c)) => Outcome::done(c, \"d\"), Ok(None) => Outcome::done(\"d\"), Err(_) => Outcome::failed(\"f\") }".to_string(), "`Outcome::done` 的第一个参数要的是一份回执（Change），这里是 Str"),
        ("match fs::tighten(\"/etc/a\") { Ok(Some(c)) => Outcome::done(c, \"d\"), Ok(None) => Outcome::nothing(\"n\"), Err(_) => Outcome::reverted(\"r\") }".to_string(), "`Outcome::reverted` 的第一个参数要的是一份回执（Change），这里是 Str"),
        ("let Ok(c) = fs::tighten(\"/etc/a\") else { return Outcome::failed(\"f\"); }; Outcome::done(c, \"d\")".to_string(), "回执还包在里面"),
        (held("Outcome::done(c.with(\"x\"), \"d\")"), "Change"),
    ] {
        assert!(e(&body).contains(why), "{body}\n{}", e(&body));
    }
    // `let … else` 对不上的那一边没有回执就可以：Ok(c) 对不上是 Err，Ok(Some(c)) 对不上是 Ok(None) 和 Err。
    ok("let Ok(c) = fs::tighten(\"/etc/a\") else { return Outcome::failed(\"f\"); }; match c { Some(c) => Outcome::reverted(c, \"r\"), None => Outcome::nothing(\"n\") }");
    // 放回执和结论的变量最多 64 个。
    let many = |n: usize| (0..n).map(|i| format!("if fs::exists(\"/etc/b\") {{ let o{i} = Outcome::nothing(\"n\"); return o{i}; }} ")).collect::<String>() + &held("Outcome::done(c, \"d\")");
    ok(&many(63));
    assert!(e(&many(64)).contains("放回执和结论的变量最多 64 个"));
}

/// 自己定义的类型：核心表示里是一张表，名字只留在表里；造值、取成员、模式都只说「第几个类型的第几种情况、第几个成员」。
#[test]
fn own_types_become_a_table_and_numbers() {
    let text = "struct Token { kind: Kind, at: Int } enum Kind { Nil, Num(Int), Name(Str), Both(Str, Int) } check t() -> Finding total { let k = Kind::Both(\"a\", 2); let t = Token { kind: k, at: 7 }; let Token { at: pos, kind: inner } = t; if pos > t.at { } match inner { Kind::Num(n) => { if n > 0 { } } _ => {} } Finding::pass() }";
    let program = check_source(text).unwrap();
    assert!(program.uses_types() && program.version() == 9);
    let core = print::program(&program).compact();
    // 写的时候 Token 在前；表里被提到的排在前面（一个类型只能提到排在它前面的）。struct 就是只有一种情况的类型。
    assert!(core.contains("(types (%0 Kind enum (Nil) (Num Int) (Name Str) (Both Str Int)) (%1 Token struct (Token %0 Int)))"), "{core}");
    assert!(core.contains("(let $0 (make .3 %0 \"a\" 2))") && core.contains("(let $1 (make .0 %1 $0 7))"), "{core}");
    // 模式里成员写的先后随便，出来的照定义里的先后；取成员说的是第几个。
    let local = |name: &str| program.locals.iter().position(|l| l.name == name).unwrap();
    assert!(core.contains(&format!("(let (.0 ${} ${}) $1)", local("inner"), local("pos"))), "{core}");
    assert!(core.contains("(field .1 $1)") && core.contains("(arm (.1 $"), "{core}");
    // 没有自己定义类型的程序照旧，和以前一个字节都不差。
    assert!(!check_source(&source(PASS)).unwrap().uses_types());

    // 表里的先后是“先用到的在前”，和写的先后没有关系。
    let order = |body: &str| {
        let p = check_source(&format!("struct Zed {{ v: Int }} struct Abe {{ v: Int }} check t() -> Finding total {{ {body} Finding::pass() }}")).unwrap();
        p.types.iter().map(|d| d.name().to_string()).collect::<Vec<_>>().join(" ")
    };
    assert_eq!(order("let a = Abe { v: 1 }; let z = Zed { v: a.v }; if z.v > 0 { }"), "Abe Zed");
    assert_eq!(order("let z = Zed { v: 1 }; let a = Abe { v: z.v }; if a.v > 0 { }"), "Zed Abe");

    // 函数收得了、交得出；泛型函数照用到的类型出一份，名字里带着类型的名字。
    let fns = "struct Pair { left: Int, right: Int } fn swap(p: Pair) -> Pair { Pair { left: p.right, right: p.left } } fn or<T>(found: Option<T>, fallback: T) -> T { match found { Some(x) => x, None => fallback } }";
    let program = check_source(&with(fns, "let absent: Option<Pair> = None; if or(absent, swap(Pair { left: 1, right: 2 })).left > 1 { } Finding::pass()")).unwrap();
    assert_eq!(program.funcs.iter().map(|f| f.name.as_str()).collect::<Vec<_>>(), ["swap", "or<Pair>"]);
    // 两个类型成员一模一样，也不是同一个类型。
    let twins = "struct Pair { left: Int, right: Int } struct Twin { left: Int, right: Int } fn sum(p: Pair) -> Int { p.left + p.right }";
    assert_eq!(check_source(&with(twins, "if sum(Twin { left: 1, right: 2 }) > 0 { } Finding::pass()")).unwrap_err().msg, "`sum` 的参数 `p` 要的是 Pair，这里是 Twin");
}

/// 调用自己的函数（S25）：核心表示里多一段——深度是第几个参数、从外面调用一次函数体最多走几遍、走完了交出什么。
/// 调用自己的那一处还是一个普通的调用，指向它自己的编号。
#[test]
fn a_function_that_calls_itself_carries_its_depth_and_its_calls() {
    use wye_core::expand::{self, Size, MAX_DEEP};
    let down = |top: i64| format!("fn down(n: Int, depth: Int) -> Int requires n >= 0 && n <= 100 && depth >= 0 && depth <= {top} decreases depth calls 16 else 0 {{ if depth <= 0 {{ return n; }} down(n, depth - 1) }}");
    let probe = |top: i64| format!("{} probe p(a: Str max 64) -> Int {{ down(a.len(), {top}) }}", down(top));
    let program = check_source(&probe(8)).unwrap();
    let text = print::program(&program).compact();
    assert!(text.contains("(fn #0 down (params $1 $2) Int (contract (needs (within 0 100) (within 0 8))) (recur (decreases p1) (calls 16) (else 0)) (block Int (if Unit (<= $2 0) (block Never (return $1))) (value (invoke #0 $1 (- $2 1)))))"), "{text}");
    assert!(text.contains("(block Int (value (invoke #0 (call Str.len $0) 8)))"), "{text}");
    // 同一时刻最多几层在跑：深度的范围里有几个数。
    assert!(program.uses_recursion());
    assert_eq!((program.funcs[0].levels(), program.funcs[0].depths()), (Some(9), Some((0, 8))));
    // 没有这种函数的程序，这几样都没有。
    let plain = check_source("fn same(n: Int) -> Int { n } probe p(a: Str max 64) -> Int { same(a.len()) }").unwrap();
    assert!(!plain.uses_recursion() && plain.funcs[0].recur.is_none() && plain.funcs[0].levels().is_none());

    // 套了几层。函数体：块 1 层，里面最深的是 if → 它的块 → return → n，一共 5 层；调用自己的那一处是 调用 → 减 → depth，只有 4 层。
    // 核对的时候函数只走一遍，所以程序是 块 → 调用 → 函数体，7 层；个数是 调用、.len()、a、8 四个（带契约的函数不接进来）。
    // 执行的时候最多 9 层同时在跑，函数体的 5 层就有 9 份：9 × 5，再加外面那两层。
    assert_eq!(expand::check(&program).map_err(|e| e.1.msg), Ok(Size { nodes: 4, depth: 7, deep: 9 * 5 + 2 }));
    let deepest = check_source(&probe(64)).unwrap();
    assert_eq!(expand::check(&deepest).map_err(|e| e.1.msg), Ok(Size { nodes: 4, depth: 7, deep: 65 * 5 + 2 }));
    // 执行时的层数有自己的上限。函数体里一层套一层的 if：每个 if 连它的块是 2 层，k 个就是 2k + 4 层（最里面是 return → 调用 → 减 → depth），外面的块再 1 层。
    let nested = |k: usize| format!("fn down(n: Int, depth: Int) -> Int requires n >= 0 && n <= 100 && depth >= 0 && depth <= 64 decreases depth calls 16 else 0 {{ if depth <= 0 {{ return n; }} {}return down(n, depth - 1);{} n }} probe p(a: Str max 64) -> Int {{ down(a.len(), 64) }}", "if n > 0 { ".repeat(k), " }".repeat(k));
    // 65 × (2k + 5) + 2 不超过 2,048：k 最多 13。
    const { assert!(65 * (2 * 13 + 5) + 2 <= MAX_DEEP && 65 * (2 * 14 + 5) + 2 > MAX_DEEP) };
    assert_eq!(expand::check(&check_source(&nested(13)).unwrap()).map(|s| (s.depth, s.deep)).map_err(|e| e.1.msg), Ok((2 * 13 + 5 + 2, 65 * (2 * 13 + 5) + 2)));
    let d = check_source(&nested(14)).unwrap_err();
    assert!(d.msg.contains("函数 `down` 执行起来套得太深") && d.msg.contains(&format!("这里是 {}", 65 * (2 * 14 + 5))), "{}", d.msg);

    // 它调用的别的函数照旧排在它前面；它调用自己不算绕圈。别的函数调用它，和调用哪个函数都一样。
    let program = check_source(&format!("fn twice(n: Int) -> Int {{ down(n, 8) + down(n, 3) }} {} probe p(a: Str max 64) -> Int {{ twice(a.len()) + one() }} fn one() -> Int {{ 1 }}", down(8).replace("return n;", "return one();"))).unwrap();
    let names: Vec<_> = program.funcs.iter().map(|f| (f.name.as_str(), f.recur.is_some())).collect();
    assert_eq!(names, [("one", false), ("down", true), ("twice", false)]);
    // 只有它自己调用自己、没有别人调用的函数，等于没有用到。
    let d = check_source(&format!("{} probe p(a: Str max 64) -> Int {{ a.len() }}", down(8))).unwrap_err();
    assert_eq!(d.msg, "函数 `down` 没有被调用过");
    // 次数用完以后交出的值：类型就是函数的返回类型，`None` 这样的不用标注。
    let opt = check_source("fn find(n: Int, depth: Int) -> Option<(Int, Str)> requires depth >= 0 && depth <= 8 decreases depth calls 4 else None { if depth <= 0 { return Some((n, \"x\")); } find(n, depth - 1) } probe p(a: Str max 64) -> Bool { find(a.len(), 8) == None }");
    assert!(opt.is_err_and(|d| d.msg.contains("==")), "Option 不能用 == 比");
    let opt = check_source("fn find(n: Int, depth: Int) -> Option<(Int, Str)> requires depth >= 0 && depth <= 8 decreases depth calls 4 else None { if depth <= 0 { return Some((n, \"x\")); } find(n, depth - 1) } probe p(a: Str max 64) -> Bool { match find(a.len(), 8) { Some(_) => true, None => false } }").unwrap();
    assert!(print::program(&opt).compact().contains("(recur (decreases p1) (calls 4) (else (make None "));
}
