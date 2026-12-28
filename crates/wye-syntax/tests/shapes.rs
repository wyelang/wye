//! 语法树的形状：优先级、结合方向、各种写法读出来是什么。

use wye_syntax::ast::Parsed;
use wye_syntax::parser::{parse_module_on_this_stack, MAX_DEPTH, MAX_SOURCE};
use wye_syntax::{dump, parse, parse_any, parse_module, Diag};

/// 把一段语句包进一个 check 里，返回程序体印出来的样子（去掉最外层的 `(block …)`）。
fn body(stmts: &str) -> String {
    let text = format!("check t() -> Finding {{ {stmts} }}");
    let file = parse(&text).unwrap_or_else(|d| panic!("{stmts}: {} {:?}", d.msg, d.span));
    let all = dump::block(&file.check.body).compact();
    all.strip_prefix("(block ").and_then(|s| s.strip_suffix(')')).unwrap_or("").to_string()
}

/// 一个表达式印出来的样子。
fn expr(e: &str) -> String {
    let got = body(e);
    got.strip_prefix("(value ").and_then(|s| s.strip_suffix(')')).unwrap_or_else(|| panic!("{e} is not a tail expression: {got}")).to_string()
}

fn err(stmts: &str) -> Diag {
    parse(&format!("check t() -> Finding {{ {stmts} }}")).expect_err(stmts)
}

#[test]
fn operators_bind_the_way_rust_does() {
    assert_eq!(expr("a || b && c == d | e & f + g * h"), "(|| a (&& b (== c (| d (& e (+ f (* g h)))))))");
    assert_eq!(expr("a * b + c & d | e == f && g || h"), "(|| (&& (== (| (& (+ (* a b) c) d) e) f) g) h)");
    assert_eq!(expr("a - b - c"), "(- (- a b) c)", "left associative");
    assert_eq!(expr("a / b % c * d"), "(* (% (/ a b) c) d)");
    assert_eq!(expr("a || b || c"), "(|| (|| a b) c)");
    // C 语言里这一句是 mode & (0o002 != 0)，是个老坑；这里和 Rust 一样。
    assert_eq!(expr("mode & 0o002 != 0"), "(!= (& mode 2) 0)");
    assert_eq!(expr("!a && -b < 3"), "(&& (! a) (< (neg b) 3))");
    assert_eq!(expr("!!a"), "(! (! a))");
    assert_eq!(expr("a - -b"), "(- a (neg b))");
    assert_eq!(expr("(a + b) * c"), "(* (+ a b) c)");
    assert_eq!(expr("!line.is_empty()"), "(! (.is_empty line))", "postfix binds tighter than unary");
    assert!(err("a < b < c").msg.contains("比较不能连着写"));
    assert!(err("a == b != c").msg.contains("比较不能连着写"));
    assert_eq!(expr("a < b && b < c"), "(&& (< a b) (< b c))");
}

#[test]
fn an_arm_that_ends_with_a_brace_is_over() {
    // 下一支以 `(` 或者 `-` 开头：不是在调用上一支，也不是在减。
    assert_eq!(expr("match a { (x, _) => { f(x); } (_, y) => { g(y); } }"), expr("match a { (x, _) => { f(x); }, (_, y) => { g(y); }, }"));
    assert_eq!(expr("match a { 1 => { b } -1 => if c { d } else { e } -2 => match f { _ => g } _ => h }"), expr("match a { 1 => { b }, -1 => if c { d } else { e }, -2 => match f { _ => g }, _ => h }"));
    // 所以花括号后面不能接着写运算符。
    assert!(err("match a { _ => { b } + 1 }").msg.contains("应该是一个模式"));
}

#[test]
fn a_probe_has_parameters_and_a_return_type() {
    let show = |text: &str| dump::file(&parse(text).unwrap()).compact();
    assert_eq!(show("probe p(a: Str max 8K, b: Str max 1,) -> Option<Int> total { None }"), "(probe p (params (a 8192) (b 1)) (-> (Option Int)) (total) (block (value None)))");
    // `probe` 和 `max` 只在那两个地方有特别的意思，别处照样能当名字。
    assert_eq!(expr("probe + max"), "(+ probe max)");
    assert_eq!(show("probe probe(max: Str max 1) -> Int { 1 }"), "(probe probe (params (max 1)) (-> Int) (block (value 1)))");
    assert!(parse("probe p(a: Str max 1M) -> Int { 1 }").is_ok());
}

/// 公理：`axiom fn 名字(参数) -> 类型 [requires …] [ensures …] budget steps N;`，没有函数体。
#[test]
fn an_axiom_is_a_function_without_a_body() {
    let show = |text: &str| dump::file(&parse(text).unwrap()).compact();
    let shown = show("axiom fn host_bits(net: Str max 4K) -> Int ensures result >= -1 && result <= 128 budget steps 200;\nprobe p(line: Str max 64) -> Int budget steps 300 total { host_bits(line) }");
    assert!(shown.contains("(axiom host_bits (params (net Str (max 4096))) (-> Int) (ensures (&& (>= result (neg 1)) (<= result 128))) (steps 200))"), "{shown}");
    assert!(shown.contains("(block (value (call host_bits line)))"), "{shown}");
    // 写在探针后面也行；requires 在 ensures 前面，budget 在最后。
    let shown = show("probe p(line: Str max 64) -> Int budget steps 300 total { between(1, 2) }\naxiom fn between(lo: Int, hi: Int) -> Int requires lo <= hi ensures result >= lo budget steps 9;");
    assert!(shown.contains("(axiom between (params (lo Int) (hi Int)) (-> Int) (requires (<= lo hi)) (ensures (>= result lo)) (steps 9))"), "{shown}");
    // 交出文字的：返回类型后面写最长多少。
    let shown = show("axiom fn host(url: Str max 4K) -> Option<Str> max 255 budget steps 90;\nprobe p(line: Str max 64) -> Bool budget steps 300 total { host(line) == None }");
    assert!(shown.contains("(axiom host (params (url Str (max 4096))) (-> (Option Str) (max 255)) (steps 90))"), "{shown}");
    // 函数不写这个：它交出来的文字多长是算出来的。
    assert!(parse("fn f(t: Str) -> Str max 8 { t }\nprobe p(line: Str max 64) -> Bool { f(line).is_empty() }").unwrap_err().msg.contains("函数的返回类型后面不写 max"));
    assert!(parse("axiom fn f(t: Str max 8) -> Str max 0 budget steps 5;\nprobe p(line: Str max 64) -> Bool { f(line).is_empty() }").unwrap_err().msg.contains("上限要在 1 字节到 1M 之间"));
    // `axiom` 只有在最外层、后面跟着 fn 才是这个意思；别处不能当名字用。
    assert!(parse("probe p(line: Str max 64) -> Int { let axiom = 1; 2 }").unwrap_err().msg.contains("`axiom` 是保留字，不能当名字用"));
    assert!(parse("probe p(line: Str max 64) -> Int { axiom fn f(n: Int) -> Int budget steps 5; 2 }").unwrap_err().msg.contains("公理只能写在文件的最外层"));
    // 模块里不许有公理。
    assert!(parse_module("m", "axiom fn f(n: Int) -> Int budget steps 5;\nfn g(n: Int) -> Int { n }").unwrap_err().msg.contains("公理不能写在模块里"));
}

#[test]
fn a_fix_says_what_it_changes() {
    let show = |text: &str| dump::file(&parse(text).unwrap()).compact();
    assert_eq!(
        show("fix f() -> Outcome stats \"/etc/a\" tightens \"/etc/a\", \"/etc/b\" budget steps 9 total { Outcome::nothing(\"n\") }"),
        "(fix f (-> Outcome) (stats \"/etc/a\") (tightens \"/etc/a\" \"/etc/b\") (budget (steps 9)) (total) (block (value (call Outcome::nothing \"n\"))))"
    );
    // 第二种动作写在 demotes 里；两种可以都写。
    assert_eq!(
        show("fix f() -> Outcome demotes \"/usr/bin/a\" tightens \"/etc/a\" budget steps 9 total { Outcome::nothing(\"n\") }"),
        "(fix f (-> Outcome) (demotes \"/usr/bin/a\") (tightens \"/etc/a\") (budget (steps 9)) (total) (block (value (call Outcome::nothing \"n\"))))"
    );
    // 回执的写法在语法上没有新东西：两个参数的调用、方法调用、套着的模式。
    assert_eq!(expr("Outcome::done(a.with(b), \"d\")"), "(call Outcome::done (.with a b) \"d\")");
    // 契约里的几段先后随便写；不写 tightens 在语法上也读得进来，权限那一层再拒。
    assert_eq!(show("fix f() -> Outcome total tightens \"/a\" { x }"), "(fix f (-> Outcome) (total) (tightens \"/a\") (block (value x)))");
    assert_eq!(show("fix f() -> Outcome { x }"), "(fix f (-> Outcome) (block (value x)))");
    // 函数照样写在前面或者后面。
    assert_eq!(show("fn a() -> Int { 1 } fix f() -> Outcome { x } fn b() -> Int { 2 }").matches("(fn ").count(), 2);
    // `fix`、`tightens` 只在那两个地方有特别的意思，别处照样能当名字。
    assert_eq!(expr("fix + tightens"), "(+ fix tightens)");
    assert_eq!(expr("demotes + Change"), "(+ demotes Change)");
    assert_eq!(show("fix fix() -> Outcome tightens \"/a\" { tightens }"), "(fix fix (-> Outcome) (tightens \"/a\") (block (value tightens)))");
    assert_eq!(show("check fix() -> Finding { fix }"), "(check fix (-> Finding) (block (value fix)))");
    let e = |text: &str| {
        let d = parse(text).unwrap_err();
        format!("{} {}", d.msg, d.hint.unwrap_or_default())
    };
    // 只有修复能声明动作；能声明的动作只有这一种。
    assert!(e("check c() -> Finding tightens \"/a\" { x }").contains("只有修复能声明 `tightens`"));
    assert!(e("probe p(a: Str max 1) -> Int tightens \"/a\" { 1 }").contains("只有修复能声明 `tightens`"));
    assert!(e("check c() -> Finding demotes \"/a\" { x }").contains("只有修复能声明 `demotes`"));
    assert!(e("probe p(a: Str max 1) -> Int demotes \"/a\" { 1 }").contains("只有修复能声明 `demotes`"));
    assert!(e("fn f() -> Int demotes \"/a\" { 1 } check c() -> Finding { x }").contains("demotes"));
    assert!(e("fix f() -> Outcome demotes \"/a\" demotes \"/a\" { x }").contains("demotes 里 \"/a\" 写了两次"));
    // 同一个文件写在两种动作里，语法上读得进来，权限那一层拒。
    assert!(show("fix f() -> Outcome tightens \"/a\" demotes \"/a\" { x }").contains("(tightens \"/a\") (demotes \"/a\")"));
    assert!(e("fix f() -> Outcome writes \"/a\" { x }").contains("修复不能声明 `writes`"));
    assert!(e("fix f() -> Outcome tightens \"/a\" tightens \"/a\" { x }").contains("写了两次"));
    assert!(e("fix f(a: Str max 1) -> Outcome { x }").contains("fix 不带参数"));
    assert!(e("fix f() { x }").contains("fix 要写明返回类型"));
    assert!(e("fix f() -> Outcome { x } fix g() -> Outcome { x }").contains("一个文件只写一项修复"));
    assert!(e("fix f() -> Outcome { x } check c() -> Finding { x }").contains("fix 已经在上面结束了"));
}

#[test]
fn calls_methods_fields_and_tuples() {
    assert_eq!(expr("rest.trim().parse_int()"), "(.parse_int (.trim rest))");
    assert_eq!(expr("l.process.starts_with(\"spine\")"), "(.starts_with (field l process) \"spine\")");
    assert_eq!(expr("fs::read(\"/etc/passwd\", max: 256K,)"), "(call fs::read \"/etc/passwd\" (max: 262144))", "trailing comma is fine");
    assert_eq!(expr("Finding::pass()"), "(call Finding::pass)");
    assert_eq!(expr("None"), "None");
    assert_eq!(expr("()"), "(tuple)");
    assert_eq!(expr("(a)"), "a", "parentheses alone do not make a tuple");
    assert_eq!(expr("(a,)"), "(tuple a)");
    assert_eq!(expr("(a, b + 1)"), "(tuple a (+ b 1))");
    assert_eq!(expr("\"a\\n\\\"b\\\"\""), "\"a\\n\\\"b\\\"\"");
    assert_eq!(expr("true"), "true");
    assert!(err("(a)(b)").msg.contains("只能调用有名字的函数"));
    assert!(err("f(a)(b)").msg.contains("只能调用有名字的函数"));
    assert!(err("x.f()(b)").msg.contains("只能调用有名字的函数"));
}

#[test]
fn arrays_and_indexing() {
    assert_eq!(expr("[1, 2 + 3,]"), "(array 1 (+ 2 3))", "trailing comma is fine");
    assert_eq!(expr("[(a, b)]"), "(array (tuple a b))");
    assert_eq!(expr("f([a])"), "(call f (array a))");
    assert_eq!(expr("parts[0]"), "(index parts 0)");
    assert_eq!(expr("parts[i + 1].trim()"), "(.trim (index parts (+ i 1)))", "indexing is a postfix like a method call");
    assert_eq!(expr("-a[0]"), "(neg (index a 0))", "postfix binds tighter than unary");
    assert_eq!(expr("a[b[0]]"), "(index a (index b 0))");
    // 语法上什么都能接下标；只能用在数组变量上是类型检查的事。
    assert_eq!(expr("x.lines()[0]"), "(index (.lines x) 0)");
    assert_eq!(expr("text.split(\":\").collect(max: 8)"), "(.collect (.split text \":\") (max: 8))");
    assert_eq!(body("let parts: [Str; max 8] = x;"), "(let parts (: (array Str 8)) x)");
    assert_eq!(body("let p: Option<[(Str, Int); max 2]> = None;"), "(let p (: (Option (array (tuple Str Int) 2))) None)");
    assert_eq!(body("for p in [a, b] { }"), "(for p (array a b) (block))");
    // 空的 `[]` 读得进来：它只用来声明缓冲区，别处能不能用是类型检查的事。
    assert_eq!(expr("[]"), "(array)");
    assert_eq!(body("let mut xs: [Int; max 64] = [];"), "(let-mut xs (: (array Int 64)) (array))");
    // 改缓冲区里的一个成员是一句话；往里加一个，语法上就是一句方法调用。
    assert_eq!(body("xs[i + 1] = a[0];"), "(put xs (+ i 1) (index a 0))");
    assert_eq!(body("xs.push(1);"), "(.push xs 1)");
    assert!(err("xs[0] += 1;").msg.contains("改缓冲区里的成员只能用 `=`"));
    assert!(err("f(x)[0] = 1;").msg.contains("要改成员的只能是一个变量"));
    assert!(err("a[0][1] = 1;").msg.contains("要改成员的只能是一个变量"));
    assert!(err("a[]").msg.contains("下标里要写取第几个"));
    assert!(err("a[1, 2]").msg.contains("`]`"));
    assert!(err("[1, 2").msg.contains("文件到这里就结束了") || err("[1, 2").msg.contains("`]`"));
    assert!(err("let a: [Int] = x;").hint.is_some_and(|h| h.contains("[Str; max 8]")));
    assert!(err("let a: [Int; 8] = x;").hint.is_some_and(|h| h.contains("[Str; max 8]")));
    assert!(err("let a: [Int; max] = x;").msg.contains("max 后面的上限"));
    assert!(err("let a: [Int; max 8 = x;").hint.is_some_and(|h| h.contains("[Str; max 8]")));
}

#[test]
fn statements() {
    assert_eq!(body("let x = 1;"), "(let x 1)");
    assert_eq!(body("let mut n = 0; n += 1; n = n * 2; n -= 1; n *= 3;"), "(let-mut n 0) (+= n 1) (= n (* n 2)) (-= n 1) (*= n 3)");
    assert_eq!(body("let n: Option<(Int, Str)> = None;"), "(let n (: (Option (tuple Int Str))) None)");
    assert_eq!(body("let n: Result<Option<Int>, FsError> = x;"), "(let n (: (Result (Option Int) FsError)) x)", "`>>` closes two levels");
    assert_eq!(body("let (a, b) = pair;"), "(let (tuple a b) pair)");
    assert_eq!(body("let Some((k, _)) = line.split_once(\"=\") else { continue; };"), "(let-else (Some (tuple k _)) (.split_once line \"=\") (block continue))");
    assert_eq!(body("for i in 0..10 { n += i; }"), "(for i (range 0 10) (block (+= n i)))");
    assert_eq!(body("for i in lo + 1..hi * 2 { }"), "(for i (range (+ lo 1) (* hi 2)) (block))");
    assert_eq!(body("for (k, v) in pairs { }"), "(for (tuple k v) pairs (block))");
    assert_eq!(body("return;"), "(return)");
    assert_eq!(body("return Finding::pass();"), "(return (call Finding::pass))");
    assert_eq!(body(";;"), "", "stray semicolons are ignored");
    // if、match、块出现在语句开头时自成一句，后面不用分号；最后一个表达式是块的值。
    assert_eq!(body("if a { b; } c"), "(if a (block b)) (value c)");
    assert_eq!(body("{ a; } { b }"), "(block a) (value (block (value b)))");
    assert_eq!(body("match a { _ => {} } x;"), "(match a (arm _ (block))) x");
    assert!(err("let mut (a, b) = p;").msg.contains("let mut 后面只能是一个变量名"));
    assert!(err("Foo = 1;").msg.contains("左边只能是一个变量"));
    assert!(err("a::b = 1;").msg.contains("左边只能是一个变量"));
    assert!(err("let x = for i in 0..3 { };").msg.contains("for 只能单独成句"));
}

#[test]
fn if_and_match() {
    assert_eq!(expr("if a { 1 } else if b { 2 } else { 3 }"), "(if a (block (value 1)) (if b (block (value 2)) (block (value 3))))");
    assert_eq!(expr("if a == b { 1 }"), "(if (== a b) (block (value 1)))");
    assert_eq!(
        expr("match fs::mode(p) { Ok(m) if m & 2 != 0 => 1, Ok(_) => { 2 } Err(FsError::NotFound) => 3, Err(_) => 4 }"),
        "(match (call fs::mode p) (arm (Ok m) (if (!= (& m 2) 0)) 1) (arm (Ok _) (block (value 2))) (arm (Err FsError::NotFound) 3) (arm (Err _) 4))"
    );
    assert_eq!(expr("match n { -1 | 0 => a, \"x\" => b, true => c, (1, _) => d, other => e }"), "(match n (arm (| -1 0) a) (arm \"x\" b) (arm true c) (arm (tuple 1 _) d) (arm other e))");
    assert!(err("match x { }").msg.contains("一支都没有"));
    assert!(err("match x { a b }").msg.contains("`=>`"));
    assert!(err("if a { 1 } else 2").msg.contains("else 后面"));
    assert!(err("if let Some(x) = y { }").msg.contains("let 只能单独成句"));
}

#[test]
fn contracts() {
    let shape = |src: &str| dump::file(&parse(src).unwrap()).compact();
    assert_eq!(
        shape("check c() -> Finding reads \"/etc/a\", \"/etc/b\" stats \"/etc/c\" sees ports, procs budget bytes 1M, steps 5 total { x }"),
        "(check c (-> Finding) (reads \"/etc/a\" \"/etc/b\") (stats \"/etc/c\") (sees ports procs) (budget (bytes 1048576) (steps 5)) (total) (block (value x)))"
    );
    // 契约的词只在契约的位置上是关键字，程序里照样能当变量名：`let total = 0` 太常见了。
    assert_eq!(shape("check c() -> Finding total { let total = 0; let reads = total; budget }"), "(check c (-> Finding) (total) (block (let total 0) (let reads total) (value budget)))");
    assert_eq!(shape("check c() -> Finding { x }"), "(check c (-> Finding) (block (value x)))", "no contract at all is still valid syntax; later stages reject it");
    let e = |src: &str| parse(src).unwrap_err();
    assert!(e("check c() -> Finding total total { x }").msg.contains("total 写了两次"));
    assert!(e("check c() -> Finding budget steps 1, steps 2 { x }").msg.contains("同一项预算写了两次"));
    assert!(e("check c() -> Finding budget time 5 { x }").msg.contains("预算里不认识"));
    assert!(e("check c() -> Finding reads /etc/passwd { x }").msg.contains("写成字符串"));
    assert!(e("check c() -> Finding net \"1.2.3.4\" { x }").msg.contains("不能声明 `net`"));
    assert!(e("check c() -> Finding exec \"id\" { x }").msg.contains("不能声明 `exec`"));
    assert!(e("check C() -> Finding { x }").msg.contains("小写字母开头"));
    assert!(e("check c() -> finding { x }").msg.contains("大写字母开头"));
    assert!(e("check c() -> Finding total").msg.contains("文件到这里就结束了"));
    assert!(e("").msg.contains("没有 check"));
    assert!(e("let x = 1;").msg.contains("文件要以 check 或 fn 开头"));
}

/// 函数写在 check 的外面，前后都行；别处不能写。
#[test]
fn functions_sit_outside_the_check() {
    let show = |text: &str| dump::file(&parse(text).unwrap()).compact();
    // 没有函数的文件印出来和以前一样；有函数时外面多一层 `(file …)`，函数按写的顺序排在前面。
    assert_eq!(
        show("fn first(a: Str, n: Int,) -> Option<Str> { None } check c() -> Finding { x } fn yes() -> Bool { true }"),
        "(file (fn first (params (a Str) (n Int)) (-> (Option Str)) (block (value None))) (fn yes (params) (-> Bool) (block (value true))) (check c (-> Finding) (block (value x))))"
    );
    assert_eq!(show("fn yes() -> Bool { true } probe p(a: Str max 8) -> Bool { yes() }"), "(file (fn yes (params) (-> Bool) (block (value true))) (probe p (params (a 8)) (-> Bool) (block (value (call yes)))))");
    // 调用自己定义的函数和调用标准库是同一种写法；是哪一个，类型检查时才分。
    assert_eq!(expr("first(line, 2)"), "(call first line 2)");
    let e = |src: &str| parse(src).unwrap_err();
    let check = "check a() -> Finding { x }";
    // `fn` 还是保留字：只有最外层能写，不能当名字。
    assert!(err("fn inner() -> Int { 1 } x").msg.contains("函数只能写在文件的最外层"));
    assert!(err("let fn = 1;").hint.is_some());
    assert!(e("fn yes() -> Bool { true }").msg.contains("文件里只有函数，没有 check"));
    assert!(e(&format!("fn yes() -> Bool {{ true }} {check} {check}")).msg.contains("一个文件只能有一项 check"));
    assert!(e(&format!("{check} fn yes() -> Bool {{ true }} let")).msg.contains("check 已经在上面结束了"));
    // 函数自己的契约：参数上的 max，返回类型后面的 requires、ensures（各最多一次，requires 在前）。条件读成普通的表达式。
    assert_eq!(
        show("fn f(a: Str max 4K, n: Int) -> Int requires n >= 0 && n <= 9 ensures -1 <= result { n } check c() -> Finding { x }"),
        "(file (fn f (params (a Str (max 4096)) (n Int)) (-> Int) (requires (&& (>= n 0) (<= n 9))) (ensures (<= (neg 1) result)) (block (value n))) (check c (-> Finding) (block (value x))))"
    );
    assert_eq!(show("fn f(n: Int) -> Int ensures result == 1 { 1 } check c() -> Finding { x }"), "(file (fn f (params (n Int)) (-> Int) (ensures (== result 1)) (block (value 1))) (check c (-> Finding) (block (value x))))");
    assert!(e(&format!("fn f(n: Int) -> Int requires n > 0 requires n < 9 {{ n }} {check}")).msg.contains("requires 写了两次"));
    assert!(e(&format!("fn f(n: Int) -> Int ensures result > 0 ensures result < 9 {{ n }} {check}")).msg.contains("ensures 写了两次"));
    assert!(e(&format!("fn f(n: Int) -> Int ensures result > 0 requires n < 9 {{ n }} {check}")).msg.contains("requires 要写在 ensures 的前面"));
    assert!(e(&format!("fn f(n: Int) -> Int requires {{ n }} {check}")).msg.contains("requires 后面没有写条件"));
    assert!(e(&format!("fn f(a: Str max 0) -> Bool {{ true }} {check}")).msg.contains("1 字节到 1M 之间"));
    assert!(e(&format!("fn f(a: Str max) -> Bool {{ true }} {check}")).msg.contains("max 后面的上限"));
    // `requires`、`ensures` 只在这里有意思，别处还是保留字；check 上不能写。
    assert!(err("let requires = 1;").hint.is_some());
    assert!(e("check c() -> Finding requires true { x }").msg.contains("check 的契约里没有 `requires`"));
    // 函数上没有 check 的那几样契约；参数不能改。
    assert!(e(&format!("fn yes() {{ true }} {check}")).msg.contains("函数要写明返回类型"));
    assert!(e(&format!("fn yes() -> Bool total {{ true }} {check}")).msg.contains("函数上不写 `total`"));
    assert!(e(&format!("fn f(n: Int) -> Int requires n > 0 total {{ n }} {check}")).msg.contains("函数上不写 `total`"));
    assert!(e(&format!("fn yes(mut a: Int) -> Bool {{ true }} {check}")).msg.contains("函数的参数不能改"));
    assert!(e(&format!("fn yes(a) -> Bool {{ true }} {check}")).msg.contains("没有写类型"));
    assert!(e(&format!("fn Yes() -> Bool {{ true }} {check}")).msg.contains("小写字母开头"));
    // 泛型函数：名字后面的尖括号里是类型参数，每个一个大写字母。参数和返回类型里用到它的地方读成普通的类型名，是不是类型参数类型检查时才分。
    assert_eq!(
        show("fn or<T>(x: Option<T>, d: T) -> T { d } fn swap<A, B,>(p: (A, B)) -> (B, A) { p } check c() -> Finding { x }"),
        "(file (fn or (generics T) (params (x (Option T)) (d T)) (-> T) (block (value d))) (fn swap (generics A B) (params (p (tuple A B))) (-> (tuple B A)) (block (value p))) (check c (-> Finding) (block (value x))))"
    );
    // 带契约的也一样写；`max` 可以写在类型参数上。
    assert_eq!(show("fn f<T>(x: T max 4K, n: Int) -> T requires n > 0 { x } check c() -> Finding { x }"), "(file (fn f (generics T) (params (x T (max 4096)) (n Int)) (-> T) (requires (> n 0)) (block (value x))) (check c (-> Finding) (block (value x))))");
    // 类型参数后面可以带一个约束，只有 `Eq` 这一种；没带的印出来和以前一样。
    assert_eq!(
        show("fn is<T: Eq>(x: Option<T>, w: T) -> Bool { w } fn f<A, B: Eq,>(a: A, b: B) -> A { a } check c() -> Finding { x }"),
        "(file (fn is (generics (T Eq)) (params (x (Option T)) (w T)) (-> Bool) (block (value w))) (fn f (generics A (B Eq)) (params (a A) (b B)) (-> A) (block (value a))) (check c (-> Finding) (block (value x))))"
    );
    // 没有类型参数的函数印出来和以前一样。
    assert!(!show("fn f(n: Int) -> Int { n } check c() -> Finding { x }").contains("generics"));
    for (src, said) in [
        ("fn f<t>(x: t) -> t { x }", "类型参数的名字要是一个大写字母"),
        ("fn f<Item>(x: Item) -> Item { x }", "类型参数的名字要是一个大写字母"),
        ("fn f<T: Ord>(x: T) -> T { x }", "类型参数的约束只有 Eq 一种，这里是 `Ord`"),
        ("fn f<T: Eq + Eq>(x: T) -> T { x }", "一个类型参数只写一个约束"),
        ("fn f<T: >(x: T) -> T { x }", "冒号后面要写约束的名字 Eq"),
        ("fn f<T: 1>(x: T) -> T { x }", "冒号后面要写约束的名字 Eq"),
        ("fn f<T: Eq<Int>>(x: T) -> T { x }", "`,` 或 `>`"),
        ("fn f<T: Eq = Int>(x: T) -> T { x }", "类型参数没有默认值"),
        ("fn f<T = Int>(x: T) -> T { x }", "类型参数没有默认值"),
        ("fn f<>(x: Int) -> Int { x }", "尖括号里没有写类型参数"),
        ("fn f<T, T>(x: T) -> T { x }", "类型参数 `T` 写了两次"),
        ("fn f<A, B, C, D, E>(a: A, b: B, c: C, d: D, e: E) -> A { a }", "一个函数最多 4 个类型参数"),
        ("fn f<T(x: T) -> T { x }", "`,` 或 `>`"),
        ("fn f<T x: T) -> T { x }", "`,` 或 `>`"),
        ("fn f<1>(x: Int) -> Int { x }", "类型参数的名字"),
    ] {
        assert!(e(&format!("{src} {check}")).msg.contains(said), "{src}: {}", e(&format!("{src} {check}")).msg);
    }
    // 四个是许的。
    assert!(parse(&format!("fn f<A, B, C, D>(a: A, b: B, c: C, d: D) -> A {{ a }} {check}")).is_ok());
    // 调用的时候不写类型参数；check、probe、fix 不带类型参数。
    assert!(err("let a = f::<Int>(1);").msg.contains("调用的时候不写类型参数"));
    assert!(e("check c<T>() -> Finding { x }").msg.contains("check 不带类型参数"));
    assert!(e("probe p<T>(a: Str max 8) -> Bool { true }").msg.contains("probe 不带类型参数"));
    assert!(e("fix f<T>() -> Outcome { x }").msg.contains("fix 不带类型参数"));
    // 尖括号在别处还是比大小。
    assert_eq!(expr("a < b"), "(< a b)");
    // 别的定义还是没有。
    assert!(e(&format!("trait A {{}} {check}")).msg.contains("现在还不支持 `trait`"));
    assert!(e(&format!("impl A {{}} {check}")).msg.contains("Wye 的类型不带方法"));
}

#[test]
fn uses_come_first_and_a_module_holds_only_functions() {
    let show = |text: &str| dump::file(&parse(text).unwrap()).compact();
    // 引入写在最前面；只引入一个函数时花括号可以不写。
    assert_eq!(
        show("use text::{field, key_value,}; use mount::hardened; check c() -> Finding { x }"),
        "(file (use text field key_value) (use mount hardened) (check c (-> Finding) (block (value x))))"
    );
    // 引入的函数调用起来和自己定义的一样，前面不带模块名。
    assert_eq!(show("use m::{f}; fn g() -> Int { f() } check c() -> Finding { x }"), "(file (use m f) (fn g (params) (-> Int) (block (value (call f)))) (check c (-> Finding) (block (value x))))");
    // `use` 别处还是保留字。
    assert!(err("let use = 1;").msg.contains("保留字"));
    assert!(err("use m::{f}; x").msg.contains("use 只能写在文件的最前面"));

    // 模块：只有引入和函数。
    let module = |text: &str| parse_module("m", text).map(|m| dump::module(&m).compact()).map_err(|d| d.msg);
    assert_eq!(module("use text::{f}; fn g() -> Int { f() } fn h() -> Bool { true }").unwrap(), "(module m (use text f) (fn g (params) (-> Int) (block (value (call f)))) (fn h (params) (-> Bool) (block (value true))))");
    assert_eq!(module("").unwrap_err(), "模块里没有函数");
    assert_eq!(module("use text::{f};").unwrap_err(), "模块里没有函数");
    assert_eq!(module("fn g() -> Int { 1 } check c() -> Finding { x }").unwrap_err(), "模块里只能有函数，这里却是一项 check");
    assert_eq!(module("probe p(a: Str max 8) -> Int { 1 }").unwrap_err(), "模块里只能有函数，这里却是一个探针");
    assert_eq!(module("fn g() -> Int { 1 } use text::{f};").unwrap_err(), "use 要写在文件的最前面");
    assert!(module("fn g() -> Int { 1 } }").unwrap_err().contains("模块里只能有 use、fn、struct 和 enum"));
    assert!(module("const A: Int = 1; fn g() -> Int { 1 }").unwrap_err().contains("现在还不支持 `const`"));

    // 不知道是哪一种的时候：有 check 的是程序，只有函数的是模块。
    assert!(matches!(parse_any("m", "fn g() -> Int { 1 }"), Ok(Parsed::Module(m)) if m.name == "m" && m.funcs.len() == 1));
    assert!(matches!(parse_any("m", "fn g() -> Int { 1 } check c() -> Finding { x }"), Ok(Parsed::Program(f)) if f.funcs.len() == 1));
    assert_eq!(parse_any("m", "").unwrap_err().msg, "文件里没有 check");
    assert_eq!(parse_any("m", "use a::{f};").unwrap_err().msg, "文件里没有 check");
    // 要的是程序，给的却只有函数：照旧报错。
    assert_eq!(parse("fn g() -> Int { 1 }").unwrap_err().msg, "文件里只有函数，没有 check");
}

/// 自己定义的类型：写在最外层，和函数一样先后随便；造一个值、取成员、拆开，各是什么样。
#[test]
fn types_are_defined_at_the_top_and_built_and_taken_apart() {
    let check = "check c() -> Finding { x }";
    let show = |text: &str| dump::file(&parse(text).unwrap()).compact();
    let e = |text: &str| parse(text).unwrap_err();
    assert_eq!(
        show(&format!("struct Token {{ kind: Int, text: Str, }} enum Lex {{ Word(Token), Pair(Int, Int), End }} {check}")),
        "(file (struct Token (kind Int) (text Str)) (enum Lex (Word Token) (Pair Int Int) End) (check c (-> Finding) (block (value x))))"
    );
    // 写在 check 后面、夹在函数中间都行；印出来类型在前。
    assert_eq!(
        show(&format!("fn f() -> Int {{ 1 }} {check} enum Kind {{ A, B }} fn g() -> Int {{ 2 }}")),
        "(file (enum Kind A B) (fn f (params) (-> Int) (block (value 1))) (fn g (params) (-> Int) (block (value 2))) (check c (-> Finding) (block (value x))))"
    );
    // 造一个 struct 的值；成员的值是任意的式子，可以再套一个。
    assert_eq!(expr("Token { kind: 1 + 2, text: line.trim() }"), "(record Token (kind: (+ 1 2)) (text: (.trim line)))");
    assert_eq!(expr("Pair { a: Token { kind: 1, text: t, }, b: (1, 2) }"), "(record Pair (a: (record Token (kind: 1) (text: t))) (b: (tuple 1 2)))");
    // 变体照旧是“类型名::变体名”，带值的像调用。取成员是点。
    assert_eq!(expr("Lex::Word(t)"), "(call Lex::Word t)");
    assert_eq!(expr("Lex::End"), "Lex::End");
    assert_eq!(expr("t.kind + next(s).text.len()"), "(+ (field t kind) (.len (field (call next s) text)))");
    // 条件后面的花括号还是一段代码：只有“大写名字 { 名字: ”“大写名字 { 名字, ”才是在造值。
    assert_eq!(expr("if x == None { y } else { z }"), "(if (== x None) (block (value y)) (block (value z)))");
    assert_eq!(expr("if t == Token { kind: 1, text: s } { 1 } else { 2 }"), "(if (== t (record Token (kind: 1) (text: s))) (block (value 1)) (block (value 2)))");
    assert_eq!(expr("match Lex::End { _ => 1 }"), "(match Lex::End (arm _ 1))");
    // 模式：struct 是花括号里每个成员一个子模式；变体照旧。
    assert_eq!(expr("match t { Token { kind: 1 | 2, text: name } => name, Token { kind: _, text: _ } => s }"), "(match t (arm (record Token (kind: (| 1 2)) (text: name)) name) (arm (record Token (kind: _) (text: _)) s))");
    assert_eq!(expr("match l { Lex::Word(Token { kind: k, text: _ }) => k, Lex::Pair(a, _) => a, Lex::End => 0 }"), "(match l (arm (Lex::Word (record Token (kind: k) (text: _))) k) (arm (Lex::Pair a _) a) (arm Lex::End 0))");
    let text = "struct Pt { a: Int } check c() -> Finding { let Pt { a: n } = p; x }";
    assert!(show(text).contains("(let (record Pt (a: n)) p)"));

    // 写错了的：每一种都说得出该怎么写。
    for (src, said) in [
        ("struct token { a: Int }", "类型的名字 `token` 要用大写字母开头"),
        ("struct T { a: Int }", "类型的名字 `T` 只有一个字母"),
        ("enum E { A }", "类型的名字 `E` 只有一个字母"),
        ("struct Pair<T> { a: T }", "自己定义的类型不带类型参数"),
        ("enum Maybe<T> { Yes(T), No }", "自己定义的类型不带类型参数"),
        ("struct Pair(Int, Int);", "struct 的成员要有名字"),
        ("struct Pair;", "`Pair` 后面少了花括号里的定义"),
        ("struct Pair { }", "struct 里一个成员都没有"),
        ("struct Pair { A: Int }", "成员的名字 `A` 要用小写字母开头"),
        ("struct Pair { a Int }", "成员 `a` 后面少了 `: 类型`"),
        ("struct Pair { a: int }", "类型名 `int` 要用大写字母开头"),
        ("struct Pair { a: Int };", "类型的定义后面不写分号"),
        ("struct Pair { a: Int b: Int }", "`,` 或者 `}`"),
        ("enum Kind { }", "enum 里一种情况都没有"),
        ("enum Kind { a, B }", "变体的名字 `a` 要用大写字母开头"),
        ("enum Kind { A { x: Int }, B }", "变体带的值没有名字"),
        ("enum Kind { A = 1, B }", "变体不能指定数值"),
        ("enum Kind { A(), B }", "括号里没有写带的是什么类型的值"),
        ("enum Kind { A, B };", "类型的定义后面不写分号"),
        ("enum Kind { A B }", "`,` 或者 `}`"),
        ("enum struct { A }", "`struct` 是保留字"),
    ] {
        assert!(e(&format!("{src} {check}")).msg.contains(said), "{src}: {}", e(&format!("{src} {check}")).msg);
    }
    // 只能写在最外层；没有 impl。
    assert!(err("struct P { a: Int }").msg.contains("类型只能定义在文件的最外层"));
    assert!(err("enum K { A }").msg.contains("类型只能定义在文件的最外层"));
    assert!(e(&format!("fn f() -> Int {{ enum K {{ A }} 1 }} {check}")).msg.contains("类型只能定义在文件的最外层"));
    // 造值和模式里没有简写、没有 `..`。
    assert!(err("let t = Token { kind, text: s };").msg.contains("成员 `kind` 后面少了 `: 值`"));
    assert!(err("let t = Token { kind: 1, ..old };").msg.contains("这里不能用 `..`"));
    assert!(err("let Token { kind, text: s } = t;").msg.contains("成员 `kind` 后面少了 `: 模式`"));
    assert!(err("let Token { kind: k, .. } = t;").msg.contains("模式里不能用 `..` 略过成员"));
    assert!(err("let t = Token { kind: 1 text: s };").msg.contains("`,` 或者 `}`"));
    // 只有类型、没有 check 的文件。
    assert_eq!(e("struct Pair { a: Int }").msg, "文件里只有类型，没有 check");

    // 模块里能放类型；引入的时候大写开头的是类型。只有类型的文件也是模块。
    let module = |text: &str| parse_module("m", text).map(|m| dump::module(&m).compact()).map_err(|d| d.msg);
    assert_eq!(module("use lex::{Token, next}; enum Kind { A, B } fn g(t: Token) -> Kind { Kind::A }").unwrap(), "(module m (use lex Token next) (enum Kind A B) (fn g (params (t Token)) (-> Kind) (block (value Kind::A))))");
    assert_eq!(module("struct Pair { a: Int, b: Int }").unwrap(), "(module m (struct Pair (a Int) (b Int)))");
    assert!(matches!(parse_any("m", "struct Pair { a: Int }"), Ok(Parsed::Module(m)) if m.types.len() == 1 && m.funcs.is_empty()));
    assert!(e("use lex::{T}; check c() -> Finding { x }").msg.contains("引入不了 `T`"));
    assert!(e("use lex::{Token as Word}; check c() -> Finding { x }").msg.contains("引入的类型不能改名"));
}

/// 嵌套有上限：造值、拆开，一层套一层也不会把栈用光。
#[test]
fn records_nest_only_so_deep() {
    let deep = |n: usize| format!("let x = {}1{};", "Pair { a: ".repeat(n), " }".repeat(n));
    assert!(err(&deep(100)).msg.contains("这里太深了"));
    let deep = |n: usize| format!("let {}_{} = x;", "Pair { a: ".repeat(n), " }".repeat(n));
    assert!(err(&deep(100)).msg.contains("这里太深了"));
    let deep = |n: usize| format!("struct Pair {{ a: {}Int{} }} check c() -> Finding {{ x }}", "Option<".repeat(n), ">".repeat(n));
    assert!(parse(&deep(100)).unwrap_err().msg.contains("这里太深了"));
}

#[test]
fn a_module_is_read_at_its_own_place_on_the_line() {
    // 程序和它引入的模块的位置排在同一条数轴上：模块里读出来的位置，都从它那一段的起点数起。
    //          0         1
    //          0123456789012345678
    let text = "fn g() -> Int { 1 }";
    let m = parse_module_on_this_stack("m", text, 1000).unwrap();
    let f = &m.funcs[0];
    assert_eq!((f.span.start, f.name.span.start, f.name.span.end, f.span.end), (1000, 1003, 1004, 1019));
    // 报错也是：解析器的、词法的、文件是空的。
    let at = |text: &str| parse_module_on_this_stack("m", text, 1000).unwrap_err().span.start;
    assert_eq!(at("fn g() -> Int { 1 +"), 1019, "the file ends after the plus");
    assert_eq!(at("fn g() -> Int { \"abc"), 1016, "the string that never ends starts here");
    assert_eq!(at("fn g() -> Int { 1 } ?"), 1020);
    assert_eq!(at(""), 1000);
    assert_eq!(at("// 只有注释"), 1000 + "// 只有注释".len() as u32);
    assert_eq!(at(&" ".repeat(MAX_SOURCE + 1)), 1000);
}

#[test]
fn deep_nesting_and_huge_files_are_refused_without_blowing_the_stack() {
    let nest = |open: &str, close: &str, n: usize| format!("check t() -> Finding {{ {}x{} }}", open.repeat(n), close.repeat(n));
    assert!(parse(&nest("(", ")", 40)).is_ok(), "reasonable nesting is fine");
    for (open, close) in [("(", ")"), ("!", ""), ("-", ""), ("{", "}"), ("if a {", "}"), ("match a { _ => ", "}"), ("f(", ")"), ("a.b(", ")"), ("[", "]"), ("a[", "]")] {
        let e = parse(&nest(open, close, 2_000)).unwrap_err();
        assert!(e.msg.contains(&format!("超过了 {MAX_DEPTH} 层")), "{open}: {}", e.msg);
    }
    let deep_pat = format!("check t() -> Finding {{ let {}x{} = y; }}", "Some(".repeat(5_000), ")".repeat(5_000));
    assert!(parse(&deep_pat).unwrap_err().msg.contains("太深了"));
    let deep_ty = format!("check t() -> {}Int{} {{ x }}", "Option<".repeat(5_000), ">".repeat(5_000));
    assert!(parse(&deep_ty).unwrap_err().msg.contains("太深了"));
    // 一长串运算符、一长串方法调用读出来也是一层套一层的，同样要拦住。
    assert!(parse(&format!("check t() -> Finding {{ {}1 }}", "1 + ".repeat(40))).is_ok());
    assert!(parse(&format!("check t() -> Finding {{ {}1 }}", "1 + ".repeat(5_000))).unwrap_err().msg.contains("太深了"));
    assert!(parse(&format!("check t() -> Finding {{ x{} }}", ".trim()".repeat(5_000))).unwrap_err().msg.contains("太深了"));
    assert!(parse(&format!("check t() -> Finding {{ x{} }}", "[0]".repeat(5_000))).unwrap_err().msg.contains("太深了"));
    let deep_array = format!("check t() -> Finding {{ let a: {}Int{} = x; }}", "[".repeat(5_000), "; max 2]".repeat(5_000));
    assert!(parse(&deep_array).unwrap_err().msg.contains("太深了"));
    assert!(parse(&format!("check t() -> Finding {{ a{} }}", " || a && a == a | a & a + a * a".repeat(1_000))).unwrap_err().msg.contains("太深了"));
    // 很长但不深的程序没问题：五千条语句是平铺的。
    assert!(parse(&format!("check t() -> Finding {{ {} x }}", "n += 1;".repeat(5_000))).is_ok());
    let huge = format!("check t() -> Finding {{ {} x }}", "// 填充\n".repeat(MAX_SOURCE / 8));
    assert!(parse(&huge).unwrap_err().msg.contains("上限"));
}

/// 调用自己的函数（S25）：函数头上多两样，`decreases 参数`、`calls N else 值`，写在 requires、ensures 的后面。
#[test]
fn a_function_that_calls_itself_says_how_deep_and_how_often() {
    let show = |text: &str| dump::file(&parse(text).unwrap()).compact();
    let probe = "probe p(a: Str max 8) -> Int { down(a.len(), 8) }";
    assert_eq!(
        show(&format!("fn down(n: Int, depth: Int) -> Int requires depth >= 0 && depth <= 8 decreases depth calls 16 else 0 {{ if depth <= 0 {{ return n; }} down(n, depth - 1) }} {probe}")),
        "(file (fn down (params (n Int) (depth Int)) (-> Int) (requires (&& (>= depth 0) (<= depth 8))) (decreases depth) (calls 16 (else 0)) (block (if (<= depth 0) (block (return n))) (value (call down n (- depth 1))))) (probe p (params (a 8)) (-> Int) (block (value (call down (.len a) 8)))))"
    );
    // else 后面是一个普通的表达式：到花括号为止。写的是不是“写死的值”，类型检查时才看。
    let tail = |value: &str| {
        let text = show(&format!("fn f(depth: Int) -> Int ensures result >= 0 decreases depth calls 1_000 else {value} {{ f(depth - 1) }} {probe}"));
        let (_, rest) = text.split_once("(calls 1000 (else ").unwrap();
        rest.split_once(")) (block ").unwrap().0.to_string()
    };
    assert_eq!(tail("None"), "None");
    assert_eq!(tail("-1"), "(neg 1)");
    assert_eq!(tail("Err(ParseError::TooLong)"), "(call Err ParseError::TooLong)");
    assert_eq!(tail("(0, \"\")"), "(tuple 0 \"\")");
    assert_eq!(tail("Pair { a: 0, b: 0 }"), "(record Pair (a: 0) (b: 0))");
    assert_eq!(tail("n + 1"), "(+ n 1)");
    // 不调用自己的函数印出来和以前一样。
    assert!(!show(&format!("fn f(n: Int) -> Int {{ n }} {probe}")).contains("decreases"));
    // `decreases` 是保留字；`calls` 不是，只在函数头上那个位置有这个意思，别处照旧是普通的名字。
    assert!(err("let decreases = 1;").msg.contains("`decreases` 是保留字"));
    assert_eq!(expr("calls + 1"), "(+ calls 1)");
    assert!(parse(&format!("fn calls(calls: Int) -> Int requires calls >= 0 {{ calls }} {probe}")).is_ok());
    // 次数的上限和核心表示那边是同一个数。
    let e = |src: &str| parse(&format!("{src} {probe}")).unwrap_err().msg;
    assert!(parse(&format!("fn f(d: Int) -> Int decreases d calls 1048576 else 0 {{ f(d - 1) }} {probe}")).is_ok());
    assert!(e("fn f(d: Int) -> Int decreases d calls 1048577 else 0 { f(d - 1) }").contains("1 到 1048576 之间"));
    // 两样都要写，先 decreases 后 calls，都在 requires、ensures 的后面；check、probe、fix 上没有。
    assert!(e("fn f(d: Int) -> Int decreases d { f(d - 1) }").contains("写了 decreases，却没有写 calls"));
    assert!(e("fn f(d: Int) -> Int calls 4 else 0 { f(d - 1) }").contains("写了 calls，却没有写 decreases"));
    assert!(e("fn f(d: Int) -> Int calls 4 else 0 decreases d { f(d - 1) }").contains("decreases 要写在 calls 的前面"));
    assert!(e("fn f(d: Int) -> Int decreases d calls 4 else 0 ensures result > 0 { f(d - 1) }").contains("ensures 要写在 decreases 和 calls 的前面"));
    assert!(parse("probe p(a: Str max 8) -> Int decreases a { 1 }").is_err());
    assert!(parse("check c() -> Finding decreases n { x }").is_err());
}
