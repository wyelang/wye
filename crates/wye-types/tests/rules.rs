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
}
