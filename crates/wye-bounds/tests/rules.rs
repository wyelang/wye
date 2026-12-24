//! 这一层的规矩，一条一条地试。
//!
//! 步数都是对着价目表（`wye_core::cost`）用手算出来的，算式写在旁边；不是先跑一遍再把结果抄回来。

use wye_bounds::{check_source, measure, Measured};
use wye_syntax::Diag;

const READ: &str = "let Ok(text) = fs::read(\"/etc/x\", max: 1K) else { return Finding::skipped(\"读不了\"); };";
const NUM: &str = "let Some(n) = text.trim().parse_int() else { return Finding::skipped(\"不是数字\"); };";
const HIT: &str = "return Finding::hit(\"有\");";
const PASS: &str = "Finding::pass()";
const READS: &str = "reads \"/etc/x\"";

fn program(contract: &str, body: &str) -> String {
    format!("check t() -> Finding {contract} {{ {body} }}")
}

/// 只算最坏情况，不和预算比。
fn worst(contract: &str, body: &str) -> Result<Measured, Diag> {
    let text = program(contract, body);
    let core = wye_types::check_source(&text).unwrap_or_else(|d| panic!("{text}\n前两层就没过：{}", d.msg));
    wye_perms::check(&core).unwrap_or_else(|d| panic!("{text}\n权限没过：{}", d.msg));
    measure(&core)
}

fn steps(contract: &str, body: &str) -> u64 {
    worst(contract, body).unwrap_or_else(|d| panic!("{body}\n{}", d.msg)).steps
}

fn refused(contract: &str, body: &str) -> String {
    match worst(contract, body) {
        Ok(m) => panic!("{body}\n应该被拒，却算出了 {} 步", m.steps),
        Err(d) => d.msg,
    }
}

/// 粒换成步：64 粒一步，不足的算一步。
fn from_grains(grains: u64) -> u64 {
    grains.div_ceil(64)
}

/// 前面带着几个函数。
fn with_fns(fns: &str, contract: &str, body: &str) -> Result<Measured, Diag> {
    let text = format!("{fns} {}", program(contract, body));
    let core = wye_types::check_source(&text).unwrap_or_else(|d| panic!("{text}\n前两层就没过：{}", d.msg));
    wye_perms::check(&core).unwrap_or_else(|d| panic!("{text}\n权限没过：{}", d.msg));
    measure(&core)
}

/// 调用一次函数：调用本身 1 步，各个参数照算，再加上函数体这一次的账。
#[test]
fn a_call_costs_its_arguments_and_the_body() {
    let steps = |fns: &str, body: &str| with_fns(fns, "", body).unwrap_or_else(|d| panic!("{body}\n{}", d.msg)).steps;
    let twice = "fn twice(n: Int) -> Int { n + n }";
    // 语句 1 + if 1 + 比较 1 + 调用 1 + 参数 1 + 函数体 3（加 1、两个变量 2）+ 数字 1；最后的结论 1。
    assert_eq!(steps(twice, &format!("if twice(1) > 0 {{ }} {PASS}")), 9 + 1);
    // 调用两次收两次：语句 1 + if 1 + && 1 + 两边各 7；结论 1。
    assert_eq!(steps(twice, &format!("if twice(1) > 0 && twice(2) > 0 {{ }} {PASS}")), 3 + 2 * 7 + 1);
    // 函数体里的语句照算，两条路按贵的算：语句 1 + if 1 + 比较 3 + 离开的那一支 3（语句、return、数字）+ 最后的 n 1 = 9。
    assert_eq!(steps("fn clamp(n: Int) -> Int { if n > 9 { return 9; } n }", &format!("if clamp(1) > 0 {{ }} {PASS}")), 6 + 9 + 1);
    // 函数里再调用函数：four 的函数体是 调用 1 +（参数：调用 1 + 参数 1 + 函数体 3）+ 函数体 3 = 9。
    assert_eq!(steps(&format!("{twice} fn four(n: Int) -> Int {{ twice(twice(n)) }}"), &format!("if four(1) > 0 {{ }} {PASS}")), 6 + 9 + 1);
    // 参数是一段写在程序里的文字：比的时候按它的长度扫（63 + 3 + 2 粒）。语句 1 + if 1 + 调用 1 + 参数 2 + 函数体 3；结论 1。
    assert_eq!(steps("fn same(a: Str, b: Str) -> Bool { a == b }", &format!("if same(\"abc\", \"de\") {{ }} {PASS}")), from_grains(8 * 64 + 63 + 5 + 64));
    // 一个调用前一个两次：f(k) 是 加 1 + 两个调用各 1 + 两份 f(k-1)，也就是 4 × 2^k - 3 步。十七层是五十多万步，照样算得出来。
    let doubling = |n: u32| {
        let fns: String = (1..=n).map(|k| format!("fn f{k}() -> Int {{ f{}() + f{}() }} ", k - 1, k - 1)).collect();
        steps(&format!("fn f0() -> Int {{ 1 }} {fns}"), &format!("if f{n}() > 0 {{ }} {PASS}"))
    };
    for n in [0, 3, 17] {
        assert_eq!(doubling(n), 5 + (4 * (1u64 << n) - 3) + 1, "{n}");
    }
}

/// 函数没有自己的账：在哪里调用、给的是什么值，就照那一次来算。
#[test]
fn a_function_is_measured_where_it_is_called() {
    let share = "fn share(total: Int, parts: Int) -> Int { total / parts }";
    // 除数是 4：没问题。
    assert!(with_fns(share, "", &format!("if share(100, 4) > 0 {{ }} {PASS}")).is_ok());
    // 除数是文件里读出来的数：可能是 0。错报在函数里那个除法上，还带着是哪一次调用。
    let body = format!("{READ} {NUM} if share(100, n) > 0 {{ }} {PASS}");
    let d = with_fns(share, READS, &body).unwrap_err();
    assert!(d.msg.contains("除数可能是 0"), "{}", d.msg);
    let text = format!("{share} {}", program(READS, &body));
    assert_eq!(d.span.start as usize, text.find("parts }").unwrap());
    assert_eq!(d.via.map(|call| call.start as usize), text.find("share(100, n)"));
    // 调用之前限住了，就没问题。
    assert!(with_fns(share, READS, &format!("{READ} {NUM} if n < 1 || n > 1000 {{ return Finding::skipped(\"太大\"); }} if share(100, n) > 0 {{ }} {PASS}")).is_ok());

    // 圈数跟着参数走。函数体：let 3 + for 的头 3 + 每圈 6（圈 1、模式 1、语句 1、加 3）+ 最后的 s 1 = 7 + 6n。
    let count = "fn count(n: Int) -> Int { let mut s = 0; for _ in 0..n { s += 1; } s }";
    let steps = |body: &str| with_fns(count, "", body).unwrap_or_else(|d| panic!("{body}\n{}", d.msg)).steps;
    // 语句 1 + if 1 + 比较 1 + 调用 1 + 参数 1 + 函数体 + 数字 1；最后的结论 1。
    assert_eq!(steps(&format!("if count(3) > 0 {{ }} {PASS}")), 6 + 7 + 6 * 3 + 1);
    assert_eq!(steps(&format!("if count(10) > 0 {{ }} {PASS}")), 6 + 7 + 6 * 10 + 1);
    // 同一个程序里调用两次，各算各的。
    assert_eq!(steps(&format!("if count(3) > 0 && count(10) > 0 {{ }} {PASS}")), 3 + (4 + 7 + 6 * 3) + (4 + 7 + 6 * 10) + 1);
    // 没限住的数拿来当圈数：算不出来。
    let d = with_fns(count, READS, &format!("{READ} {NUM} if count(n) > 0 {{ }} {PASS}")).unwrap_err();
    assert!(d.msg.contains("算不出来") && d.via.is_some(), "{}", d.msg);

    // 函数交回来的数有范围：各个 return 和最后那个值合起来。这里是 0 到 100，所以能拿来当圈数。
    let clamp = "fn clamp(n: Int) -> Int { if n < 0 { return 0; } if n > 100 { return 100; } n }";
    let steps = |body: &str| with_fns(clamp, READS, body).unwrap_or_else(|d| panic!("{body}\n{}", d.msg)).steps;
    let looped = |top: &str| steps(&format!("{READ} {NUM} if clamp(n) == 0 {{ }} for i in 0..{top} {{ if i > 5 {{ {HIT} }} }} {PASS}"));
    // 比直接写 100 多出来的：调用 1 + 参数 1 + 函数体 17（两个 if 各 8：语句 1、if 1、比较 3、离开的那一支 3；最后的 n 1），少一个数字。
    assert_eq!(looped("clamp(n)") - looped("100"), 1 + 1 + 17 - 1);
}

/// 一行文字交给函数去看，账还是摊在整个文件上：和 `walking_a_file_line_by_line_is_linear` 是同一个程序，
/// 只是循环体挪进了函数。每圈多 2 步（调用 1、参数 1）：总共 6484 + 1371·m + 128·(m + 1) 粒。
#[test]
fn a_line_handed_to_a_function_is_still_paid_for_once() {
    let weak = "fn weak(line: Str) -> Bool { let line = line.trim(); line.starts_with(\"PasswordAuthentication\") && line.ends_with(\"yes\") }";
    for (max, m) in [("1K", 1u64 << 10), ("64K", 64 << 10), ("16M", 16 << 20)] {
        let body = format!(
            "let Ok(text) = fs::read(\"/etc/x\", max: {max}) else {{ return Finding::skipped(\"读不到文件\"); }};
             for line in text.lines() {{
                 if weak(line) {{ return Finding::hit(\"sshd 允许密码登录\"); }}
             }}
             {PASS}"
        );
        assert_eq!(with_fns(weak, READS, &body).unwrap(), Measured { steps: from_grains(6612 + 1499 * m), bytes: m }, "{max}");
    }
}

/// 函数在循环里 `return` 出去的那一段文字，还记得自己是从哪一行里切出来的：拿它去比，账也摊在整个文件上。
/// 总共 7105 + 2631·m 粒：
///   函数体：for 1 步 + split 3 步 + 63 + 1 粒 + 这一行的长度；每圈 10 步（圈 1、模式 1、if 1、非 1、调用 1、变量 1、离开的那一支 4），
///   最多“行长 + 1”圈；最后的 None 1 步。合起来 1024 + 641·行长。
///   外层每圈：圈 1、模式 1、match 1、调用 1、参数 1、三个模式节点 3、条件 3、最贵的那一支 3，一共 14 步；
///   比一次 63 + 4 粒外加那个词的长度（不超过这一行）；加上函数体：1987 粒，外加每个字节 642 粒。
///   外层整个：1 步 + lines（2 步 + 63 + m）+ 1987·(m + 1) + 642·m；读 74 步 + 63 + m；最后 1 步。
#[test]
fn text_returned_out_of_a_loop_remembers_where_it_was_cut_from() {
    let first = "fn first(line: Str) -> Option<Str> { for word in line.split(\" \") { if !word.is_empty() { return Some(word); } } None }";
    for (max, m) in [("1K", 1u64 << 10), ("64K", 64 << 10), ("16M", 16 << 20)] {
        let body = format!(
            "let Ok(text) = fs::read(\"/etc/x\", max: {max}) else {{ return Finding::skipped(\"读不到文件\"); }};
             for line in text.lines() {{
                 match first(line) {{
                     Some(w) if w == \"root\" => return Finding::hit(\"有\"),
                     _ => {{}}
                 }}
             }}
             {PASS}"
        );
        assert_eq!(with_fns(first, READS, &body).unwrap(), Measured { steps: from_grains(7105 + 2631 * m), bytes: m }, "{max}");
    }
}

/// 带契约的函数只核对一次：参数只知道契约里写的，账按契约里最坏的情况算，和这一次给的是什么无关。
#[test]
fn a_function_with_a_contract_is_measured_once_against_the_contract() {
    let steps = |fns: &str, body: &str| with_fns(fns, "", body).unwrap_or_else(|d| panic!("{body}\n{}", d.msg)).steps;
    // 函数体里没有跟着参数走的东西：和不带契约时一样。语句 1 + if 1 + 比较 1 + 调用 1 + 参数 1 + 函数体 3 + 数字 1；结论 1。
    assert_eq!(steps("fn twice(n: Int) -> Int requires n >= 0 && n <= 100 { n + n }", &format!("if twice(1) > 0 {{ }} {PASS}")), 9 + 1);

    // 圈数跟着参数走：函数体是 7 + 6n（见上面那条测试），n 按 requires 里最大的 10 算——给 3 还是给 10 都是这个数。
    let count = "fn count(n: Int) -> Int requires n >= 0 && n <= 10 { let mut s = 0; for _ in 0..n { s += 1; } s }";
    assert_eq!(steps(count, &format!("if count(3) > 0 {{ }} {PASS}")), 6 + 7 + 6 * 10 + 1);
    assert_eq!(steps(count, &format!("if count(10) > 0 {{ }} {PASS}")), 6 + 7 + 6 * 10 + 1);
    assert_eq!(steps(count, &format!("if count(3) > 0 && count(10) > 0 {{ }} {PASS}")), 3 + 2 * (4 + 7 + 6 * 10) + 1);

    // 给的参数不在要求的范围里：错报在那个参数上，不是报在函数里。
    let body = format!("if count(11) > 0 {{ }} {PASS}");
    let d = with_fns(count, "", &body).unwrap_err();
    assert_eq!(d.msg, "函数 `count` 要求参数 `n` 是 0 到 10 之间的数，这里给的可能是 11");
    let text = format!("{count} {}", program("", &body));
    assert_eq!((d.span.start as usize, d.via), (text.find("11)").unwrap(), None));
    // 文件里读出来的数什么都可能；调用之前限住就行了。
    let d = with_fns(count, READS, &format!("{READ} {NUM} if count(n) > 0 {{ }} {PASS}")).unwrap_err();
    assert_eq!(d.msg, "函数 `count` 要求参数 `n` 是 0 到 10 之间的数，这里给的可能是任何数");
    assert!(d.hint.as_deref().unwrap().contains("if x >= 0 && x <= 10 {"), "{:?}", d.hint);
    assert!(with_fns(count, READS, &format!("{READ} {NUM} if n < 0 || n > 10 {{ return Finding::skipped(\"太大\"); }} if count(n) > 0 {{ }} {PASS}")).is_ok());
    // 只限了一头的，另一头照样什么都可能。
    let d = with_fns("fn small(n: Int) -> Int requires n <= 10 { if n > 3 { return 3; } 0 }", READS, &format!("{READ} {NUM} if n < 0 {{ return Finding::pass(); }} if small(n) > 0 {{ }} {PASS}")).unwrap_err();
    assert_eq!(d.msg, "函数 `small` 要求参数 `n` 是不超过 10 的数，这里给的可能是不小于 0 的数");

    // 函数里的错报在函数里，没有“是哪一次调用”：它是单独核对的。同样的写法不带契约时是通的（那时 n 是 3）。
    let open = "fn count(n: Int) -> Int ensures result >= 0 { let mut s = 0; for _ in 0..n { s += 1; } s }";
    let body = format!("if count(3) > 0 {{ }} {PASS}");
    let d = with_fns(open, "", &body).unwrap_err();
    assert!(d.msg.contains("算不出来") && d.hint.as_deref().unwrap().contains("函数 `count` 带着契约，是单独核对的"), "{} / {:?}", d.msg, d.hint);
    assert_eq!((d.span.start as usize, d.via), (open.find("n {").unwrap(), None));
    assert!(with_fns(&open.replace(" ensures result >= 0", ""), "", &body).is_ok());

    // 带契约的函数里调用不带契约的：那一个还是照这一次给的参数走，错在它里面时带着是哪一次调用。
    let share = "fn share(total: Int, parts: Int) -> Int { total / parts }";
    let half = "fn half(n: Int) -> Int requires n >= 0 && n <= 9 { share(100, n) }";
    let d = with_fns(&format!("{share} {half}"), "", &format!("if half(3) > 0 {{ }} {PASS}")).unwrap_err();
    assert!(d.msg.contains("除数可能是 0"), "{}", d.msg);
    assert_eq!(d.via.map(|call| call.start as usize), Some(share.len() + 1 + half.find("share(100, n)").unwrap()));
    assert!(with_fns(&format!("{share} {}", half.replace("n >= 0", "n >= 1")), "", &format!("if half(3) > 0 {{ }} {PASS}")).is_ok());
}

/// 带契约的函数核对一次，每处调用只是查一下账：三十个函数、每个把前一个调用两次，
/// 不带契约时展开以后有四十亿个表达式（类型那一层就拒了），带着契约一眨眼算完。步数照样是那么多。
#[test]
fn a_function_with_a_contract_is_not_walked_again_at_each_call() {
    let fns: String = (1..=30).map(|k| format!("fn f{k}() -> Int ensures result >= 1 {{ f{}() + f{}() }} ", k - 1, k - 1)).collect();
    let fns = format!("fn f0() -> Int ensures result == 1 {{ 1 }} {fns}");
    let began = std::time::Instant::now();
    let measured = with_fns(&fns, "", &format!("if f30() == 0 {{ }} {PASS}")).unwrap_or_else(|d| panic!("{}", d.msg));
    // f0 的函数体 1 步；f(k) 的是“加”1 步、两次调用各 1 步、两份 f(k-1)：4 × 2^k - 3。
    // 程序体：语句 1 + if 1 + 比较 1 + 调用 1 + 函数体 + 数字 1；结论 1。
    assert_eq!(measured.steps, 6 + (4 * (1u64 << 30) - 3));
    assert!(began.elapsed() < std::time::Duration::from_secs(5), "{:?}", began.elapsed());
    // 交出来的数也是一层一层查出来的：f30 交出 2^30，说它不到这个数就被拒。
    let d = with_fns(&fns.replace("fn f30() -> Int ensures result >= 1", "fn f30() -> Int ensures result <= 1073741823"), "", &format!("if f30() == 0 {{ }} {PASS}")).unwrap_err();
    assert_eq!(d.msg, "函数 `f30` 交出来的可能是 1073741824，ensures 保证的却是不超过 1073741823 的数");
}

/// `ensures` 是核对过的保证：算出来的范围要落在它里面。调用的地方用的是算出来的范围，不是写的那个。
#[test]
fn what_a_function_promises_is_checked_against_what_it_computes() {
    let clamp = |ensures: &str| format!("fn clamp(n: Int) -> Int {ensures} {{ if n < 0 {{ return 0; }} if n > 100 {{ return 100; }} n }}");
    let looped = |fns: &str, top: &str| with_fns(fns, READS, &format!("{READ} {NUM} if clamp(n) == 0 {{ }} for i in 0..{top} {{ if i > 5 {{ {HIT} }} }} {PASS}")).unwrap_or_else(|d| panic!("{top}\n{}", d.msg)).steps;
    // 和不带契约时同一个数（见 `a_function_is_measured_where_it_is_called`）：函数体 17 步，交出来的是 0 到 100。
    // 保证写得正好、写得宽，都是这个数：圈数照算出来的 100，不照写着的 1000。
    for ensures in ["ensures result >= 0 && result <= 100", "ensures result >= 0 && result <= 1000", "ensures result <= 100", "ensures -5 < result"] {
        assert_eq!(looped(&clamp(ensures), "clamp(n)") - looped(&clamp(ensures), "100"), 1 + 1 + 17 - 1, "{ensures}");
    }
    // 保证写窄了：错报在 ensures 上，改法里是算得出来的那个范围。
    let narrow = clamp("ensures result >= 0 && result <= 50");
    let d = with_fns(&narrow, "", &format!("if clamp(7) == 0 {{ }} {PASS}")).unwrap_err();
    assert_eq!(d.msg, "函数 `clamp` 交出来的可能是 0 到 100 之间的数，ensures 保证的却是 0 到 50 之间的数");
    assert!(d.hint.as_deref().unwrap().contains("ensures result >= 0 && result <= 100"), "{:?}", d.hint);
    assert_eq!((d.span.start as usize, d.via), (narrow.find("result >= 0").unwrap(), None));
    // 交出来的数什么都可能：没有范围可以保证。
    let d = with_fns("fn same(n: Int) -> Int ensures result >= 0 { n }", "", &format!("if same(7) == 0 {{ }} {PASS}")).unwrap_err();
    assert_eq!(d.msg, "函数 `same` 交出来的可能是任何数，ensures 保证的却是不小于 0 的数");

    // 带契约的函数交出来的范围是对它收的所有参数说的，不随这一次给的参数变窄：
    // twice 收 0 到 100，交出来的就是 0 到 200——哪怕这一次给的不超过 50。所以套两层过不了它自己的 requires。
    let twice = "fn twice(n: Int) -> Int requires n >= 0 && n <= 100 { n + n }";
    let four = "fn four(n: Int) -> Int requires n >= 0 && n <= 50 { twice(twice(n)) }";
    let d = with_fns(&format!("{twice} {four}"), "", &format!("if four(1) > 0 {{ }} {PASS}")).unwrap_err();
    assert_eq!(d.msg, "函数 `twice` 要求参数 `n` 是 0 到 100 之间的数，这里给的可能是 0 到 200 之间的数");
    assert_eq!((d.span.start as usize, d.via), (twice.len() + 1 + four.find("twice(n))").unwrap(), None));
    // twice 不带契约的话，每一次照给的参数算：0 到 50、0 到 100、0 到 200。four 的函数体 9 步，和上面那条测试里一样。
    let open = "fn twice(n: Int) -> Int { n + n }";
    let kept = four.replace("{ twice", "ensures result >= 0 && result <= 200 { twice");
    assert_eq!(with_fns(&format!("{open} {kept}"), "", &format!("if four(1) > 0 {{ }} {PASS}")).unwrap().steps, 6 + 9 + 1);
    assert!(with_fns(&format!("{open} {}", kept.replace("<= 200", "<= 199")), "", &format!("if four(1) > 0 {{ }} {PASS}")).is_err());
}

/// 带契约的函数收的文字：函数里按“这个参数的长度”记的账，到调用的地方换成这一次给的那段文字——
/// 所以一行一行交进去，账还是摊在整个文件上，和不带契约时一个数都不差。参数上的 `max` 只管“最长收多长”。
#[test]
fn a_contracted_function_is_charged_by_the_text_it_is_given() {
    // 和 `a_line_handed_to_a_function_is_still_paid_for_once` 同一个程序，参数上多了 max。
    let weak = "fn weak(line: Str max 1M) -> Bool { let line = line.trim(); line.starts_with(\"PasswordAuthentication\") && line.ends_with(\"yes\") }";
    let body = |max: &str| {
        format!(
            "let Ok(text) = fs::read(\"/etc/x\", max: {max}) else {{ return Finding::skipped(\"读不到文件\"); }};
             for line in text.lines() {{
                 if weak(line) {{ return Finding::hit(\"sshd 允许密码登录\"); }}
             }}
             {PASS}"
        )
    };
    for (max, m) in [("1K", 1u64 << 10), ("64K", 64 << 10), ("1M", 1 << 20)] {
        assert_eq!(with_fns(weak, READS, &body(max)).unwrap(), Measured { steps: from_grains(6612 + 1499 * m), bytes: m }, "{max}");
    }
    // 给的文字可能比参数上写的长：拒，错报在那个参数上。
    let short = weak.replace("max 1M", "max 4K");
    assert!(with_fns(&short, READS, &body("4K")).is_ok());
    let d = with_fns(&short, READS, &body("64K")).unwrap_err();
    assert_eq!(d.msg, "函数 `weak` 的参数 `line` 最长 4 KB，这里给的文字可能有 64 KB");
    let text = format!("{short} {}", program(READS, &body("64K")));
    assert_eq!((d.span.start as usize, d.via), (text.find("weak(line)").unwrap() + 5, None));

    // 交出来的文字还记得是从哪个参数里切出来的：到了调用的地方，就是从这一次给的那一行里切出来的。
    // 和 `text_returned_out_of_a_loop_remembers_where_it_was_cut_from` 同一个数。
    let first = "fn first(line: Str max 1M) -> Option<Str> { for word in line.split(\" \") { if !word.is_empty() { return Some(word); } } None }";
    for (max, m) in [("1K", 1u64 << 10), ("64K", 64 << 10), ("1M", 1 << 20)] {
        let body = format!(
            "let Ok(text) = fs::read(\"/etc/x\", max: {max}) else {{ return Finding::skipped(\"读不到文件\"); }};
             for line in text.lines() {{
                 match first(line) {{
                     Some(w) if w == \"root\" => return Finding::hit(\"有\"),
                     _ => {{}}
                 }}
             }}
             {PASS}"
        );
        assert_eq!(with_fns(first, READS, &body).unwrap(), Measured { steps: from_grains(7105 + 2631 * m), bytes: m }, "{max}");
    }

    let steps = |fns: &str, body: &str| with_fns(fns, "", body).unwrap_or_else(|d| panic!("{body}\n{}", d.msg)).steps;
    // 给的是写在程序里的文字：按它实际的长度收（3 和 2 个字节），不按参数上写的 1K。和不带契约时同一个数。
    assert_eq!(steps("fn same(a: Str max 1K, b: Str max 1K) -> Bool { a == b }", &format!("if same(\"abc\", \"de\") {{ }} {PASS}")), from_grains(8 * 64 + 63 + 5 + 64));
    // 文字包在别的值里传进来（这里是 Option<Str>）就说不出它是哪一段了：按参数上写的最长长度收。
    // 函数体：match 1 + 变量 1 + 三个模式节点 3 + 贵的那一支 3（比较、变量、字面量），外加比的时候扫的 63 + 1024 粒。
    // 调用的地方：语句 1 + if 1 + 调用 1 + 参数 2（Some 和里面的字面量）；结论 1。
    let empty = |max: &str| format!("fn empty(o: Option<Str>{max}) -> Bool {{ match o {{ Some(s) => s == \"\", None => true }} }}");
    let body = format!("if empty(Some(\"abc\")) {{ }} {PASS}");
    assert_eq!(steps(&empty(" max 1K"), &body), from_grains(5 * 64 + 8 * 64 + 63 + 1024 + 64));
    // 不带契约时照这一次给的算：那段文字是 3 个字节。
    assert_eq!(steps(&empty(""), &body), from_grains(5 * 64 + 8 * 64 + 63 + 3 + 64));
}

/// 探针的参数按它的 `max` 算，和一段读进来那么长的文字一样。
#[test]
fn a_probe_pays_for_the_longest_input() {
    let steps = |max: u64, body: &str| {
        let core = wye_types::check_source(&format!("probe p(a: Str max {max}) -> Bool {{ {body} }}")).unwrap();
        let m = measure(&core).unwrap();
        assert_eq!(m.bytes, 0);
        m.steps
    };
    // 调用 1、变量 1；看是不是空的不用扫。
    assert_eq!(steps(640, "a.is_empty()"), 2);
    // 比较 1、变量 1、字面量 1；扫 n 字节是 63 + n 粒（不足一步的算一步）。
    assert_eq!(steps(640, "a == \"\""), 3 + from_grains(63 + 640));
    assert_eq!(steps(641, "a == \"\""), 3 + from_grains(63 + 641));
    // for 1、调用 1、变量 1；一圈是 圈 1、模式 1、if 1（写在块的最后，不另算语句）、比较 1、变量 1、字面量 1；最后的 true 1。
    // 切一遍扫 640 字节；每一行再比一遍，加起来也只有 640 字节，外加每圈 1 字节的 "x" 和 63 粒。
    // 640 字节最多切出 640 + 1 段。
    let (rounds, body) = (641, "for l in a.lines() { if l == \"x\" { } } true");
    assert_eq!(steps(640, body), from_grains((3 + 1) * 64 + (63 + 640) + rounds * (6 * 64 + 63 + 1) + 640));
}

#[test]
fn a_step_is_a_node() {
    // 一个调用。
    assert_eq!(steps("", PASS), 1);
    // let：语句 1 + 数字 1 + 模式 1；if：语句 1 + if 1 + 比较 1 + 变量 1 + 数字 1；最后的结论 1。
    assert_eq!(steps("", &format!("let a = 1; if a > 0 {{ }} {PASS}")), 3 + 5 + 1);
    // 块本身不算步数，里面的东西照算。
    assert_eq!(steps("", &format!("{{ {{ let a = 1; if a > 0 {{ }} }} }} {PASS}")), 3 + 5 + 1 + 2);
    // if 和 else 只走一个：按贵的算（else 那个块是一个表达式节点，多一步）。
    // 条件 3；then：语句 + return + 调用 + 文字 = 4；else：块 1 + 调用 1 + 文字 1 = 3。
    assert_eq!(steps("", "let a = 1; if a > 0 { return Finding::hit(\"有\"); } else { Finding::hit(\"无\") }"), 3 + 1 + 3 + 4);
    // match：被看的值 1，每一支的模式都算试过（3 个模式节点），分支体取最贵的（调用 + 文字 = 2）。
    assert_eq!(steps("", &format!("let a = 1; match a {{ 1 => Finding::hit(\"一\"), 2 => {PASS}, _ => {PASS} }}")), 3 + 1 + 1 + 3 + 2);
    // && 两边都算。
    assert_eq!(steps("", &format!("let a = 1; if a > 0 && a < 9 {{ }} {PASS}")), 3 + (1 + 1 + 1 + 3 + 3) + 1);
}

#[test]
fn touching_the_system_and_walking_text_cost_extra() {
    // 看一次文件属性：if 1 + 调用 1 + 路径 1 + 碰系统 64 + 最贵的分支 2。
    assert_eq!(steps("stats \"/etc/x\"", "if fs::exists(\"/etc/x\") { Finding::hit(\"有\") } else { Finding::pass() }"), 69);
    // 读 1K：语句 1 + 调用 1 + 路径 1 + 数字 1 + 碰系统 64 + 模式 2 + else 里 4 = 74 步，再加上读进来的 1024 字节（16 步，往上取整多 63 粒）。
    // is_empty 不扫文字：语句 1 + if 1 + 调用 1 + 变量 1 + 分支 4 = 8。
    let read = 74 * 64 + 63 + 1024;
    assert_eq!(steps(READS, &format!("{READ} if text.is_empty() {{ {HIT} }} {PASS}")), from_grains(read + 8 * 64 + 64));
    // starts_with 要扫：文字有多长收多少（这里是 text 的 1024 字节加上 "ab" 的 2 字节）。
    let scan = 63 + 1024 + 2;
    assert_eq!(steps(READS, &format!("{READ} if text.starts_with(\"ab\") {{ {HIT} }} {PASS}")), from_grains(read + 9 * 64 + scan + 64));
    // 比两段文字也要扫。
    assert_eq!(steps(READS, &format!("{READ} if text == \"ab\" {{ {HIT} }} {PASS}")), from_grains(read + 9 * 64 + scan + 64));
    // 字符串模式按模式里那段文字的长度收：match 1 + 变量 1 + 三个模式 + 63 + 2 粒 + 最贵的分支 2。
    assert_eq!(steps(READS, &format!("{READ} match text.trim() {{ \"ab\" => Finding::hit(\"有\"), _ => {PASS} }}")), from_grains(read + (1 + 1 + 1 + 2 + 2) * 64 + (63 + 1024) + (63 + 2)));
    // 读得越多越贵：max 每多 64 字节多一步。
    let with_max = |max: &str| steps(READS, &format!("let Ok(text) = fs::read(\"/etc/x\", max: {max}) else {{ return Finding::skipped(\"读不了\"); }}; if text.is_empty() {{ {HIT} }} {PASS}"));
    assert_eq!(with_max("64K") - with_max("1K"), 63 * 1024 / 64);
}

/// 读一个目录：碰系统 64 步，每个文件（最多 256 个）再 64 步；`max:` 管的是所有文件加起来，所以逐个扫一遍内容，
/// 收的是一份 `max:`，不是 256 份。
#[test]
fn a_directory_costs_its_files_but_only_one_max() {
    let body = format!("match fs::read_dir(\"/etc/d/\", max: 1K) {{ Ok(files) => {{ for (_, c) in files {{ match c {{ Ok(t) => {{ if t.starts_with(\"ab\") {{ {HIT} }} }}, Err(_) => {{}} }} }} }}, Err(_) => {{}} }} {PASS}");
    // 循环外面：语句 1 + match 1 + 调用、路径、数字 3 + 碰系统 64 + 256 个文件各 64 + 两支的模式 4 + 分支的块 1 + for 语句 1 + 变量 1 + 结尾 1。
    let outside = (1 + 1 + 3 + 64 + 256 * 64 + 4 + 1 + 1 + 1 + 1) * 64;
    // 读的时候扫一遍，遍历存在变量里的一串再收一遍。
    let twice = 2 * (63 + 1024);
    // 一圈：这一圈 1 + 模式 3 + match 1 + 变量 1 + 两支的模式 4 + 分支的块 1 + if 1 + 调用 1 + 变量 1 + 文字 1 + 离开 4 = 19，扫 "ab" 是 63 + 2 粒。
    // （match 和 if 都写在块的最后，是块的值，不另算语句。）
    let round = 19 * 64 + 63 + 2;
    assert_eq!(steps("reads \"/etc/d/\"", &body), from_grains(outside + twice + 256 * round + 1024));
    // 换一种写法接住文件，for 的模式少两个节点，多出来的 let 是语句 1 + 变量 1 + 模式 3：一圈多 3 步。
    let whole = body.replace("for (_, c) in files {", "for file in files { let (_, c) = file;");
    assert_eq!(steps("reads \"/etc/d/\"", &whole), from_grains(outside + twice + 256 * (round + 3 * 64) + 1024));
}

#[test]
fn a_loop_costs_its_rounds() {
    // for：语句 1 + 两头的数字 2；每圈：转一圈 1 + 模式 1 + 循环体 8（if 1 + 比较 3 + 分支 4）；最后 1。
    let body = |range: &str| format!("for i in {range} {{ if i > 100 {{ {HIT} }} }} {PASS}");
    assert_eq!(steps("", &body("0..10")), 3 + 10 * 10 + 1);
    assert_eq!(steps("", &body("5..10")), 3 + 5 * 10 + 1);
    // 一圈都不转的循环。
    assert_eq!(steps("", &body("10..10")), 4);
    assert_eq!(steps("", &body("10..0")), 4);
    // 负数开头：-5 是“取负”加“数字”两个节点。
    assert_eq!(steps("", &body("-5..5")), 4 + 10 * 10 + 1);
    // 循环套循环：圈数乘起来。里层每圈 10 步，里层整个 3 + 30；外层每圈 2 + 33。
    assert_eq!(steps("", &format!("for i in 0..7 {{ for j in 0..3 {{ if i > j {{ {HIT} }} }} }} {PASS}")), 3 + 7 * (2 + 3 + 3 * 10) + 1);
    // 端口表最多 1024 项，进程表最多 4096 项。for 1 + 调用 1 + 碰系统 64；每圈 2 + if 1 + 调用 1 + 变量 1 + 分支 4。
    assert_eq!(steps("sees ports", &format!("for l in host::listeners() {{ if l.loopback() {{ {HIT} }} }} {PASS}")), 66 + 1024 * 9 + 1);
    // 名字最长 64 字节：比一次是 63 + 64 + 1 粒，正好 2 步。每圈 2 + if 1 + 比较 1 + 字段 2 + 文字 1 + 扫 2 + 分支 4。
    assert_eq!(steps("sees procs", &format!("for p in host::procs() {{ if p.name == \"x\" {{ {HIT} }} }} {PASS}")), 66 + 4096 * 13 + 1);
    // 写在程序里的文字切开：5 个字节最多 6 段。
    // for 1 + 调用 1 + 两段文字 2 + 扫（63 + 5 + 1 粒）；每圈 2 + if 1 + 调用 1 + 变量 1 + 分支 4 = 9；各段加起来不超过 5 个字节，is_empty 不扫。
    assert_eq!(steps("", &format!("for part in \"a,b,c\".split(\",\") {{ if part.is_empty() {{ {HIT} }} }} {PASS}")), from_grains(4 * 64 + 69 + 6 * 9 * 64 + 64));
}

/// 逐行处理一个文件是线性的，不是“行数 × 最长的行”。
/// 这是 `examples/07` 的写法；m 是读取的上限，总共 6484 + 1371·m 粒：
///   读：74 步 + 63 + m 粒；for 语句 1 步；lines：2 步 + 63 + m 粒；最后的结论 1 步；
///   每圈 18 步 + 三次扫（trim、starts_with、ends_with）的 3 × 63 + 22 + 3 粒 = 1366 粒，外加每个字节 3 粒；
///   最多 m + 1 圈，各圈的行加起来不超过 m 个字节：1366·(m + 1) + 3·m。
#[test]
fn walking_a_file_line_by_line_is_linear() {
    for (max, m) in [("1K", 1u64 << 10), ("64K", 64 << 10), ("256K", 256 << 10), ("16M", 16 << 20)] {
        let body = format!(
            "let Ok(text) = fs::read(\"/etc/x\", max: {max}) else {{ return Finding::skipped(\"读不到文件\"); }};
             for line in text.lines() {{
                 let line = line.trim();
                 if line.starts_with(\"PasswordAuthentication\") && line.ends_with(\"yes\") {{ return Finding::hit(\"sshd 允许密码登录\"); }}
             }}
             {PASS}"
        );
        assert_eq!(worst(READS, &body).unwrap(), Measured { steps: from_grains(6484 + 1371 * m), bytes: m }, "{max}");
    }
}

/// 行里面再按空格切：还是线性的。总共 6270 + 1860·m 粒：
///   里层每圈 10 步 + 比较的 63 + 1 粒 = 704 粒，外加每个字节 1 粒；
///   里层整个：for 1 步 + split 3 步 + 63 + 1 粒 + 这一行的长度，再加 704·(行长 + 1) + 行长 = 1024 + 706·行长；
///   外层每圈 2 步 + 里层 = 1152 粒，外加每个字节 706 粒；外层整个：1 步 + lines（2 步 + 63 + m）+ 1152·(m + 1) + 706·m；
///   读 74 步 + 63 + m；最后 1 步。
/// 一串行是边走边切的：把它存进变量、再拿来遍历，每遍历一次就重新切一遍，要再收一次扫文字的钱。
/// 不收的话，`for i in 0..1000 { for _ in ls { break; } }` 能白扫一千遍（做 S5 的解释器时查出来的）。
#[test]
fn walking_stored_lines_again_is_charged_again() {
    let read = 74 * 64 + 63 + 1024;
    // 每圈：转一圈 1 + 模式 1 + 循环体 7（if、调用、变量各 1，分支 4）= 9 步。
    let rounds = 1025 * 9 * 64;
    let body = format!("{{ if l.is_empty() {{ {HIT} }} }} {PASS}");
    // 直接遍历：语句、调用、变量 3 步，切一遍 63 + 1024。
    let direct = read + 3 * 64 + 1087 + rounds + 64;
    assert_eq!(steps(READS, &format!("{READ} for l in text.lines() {body}")), from_grains(direct));
    // 先存起来：多一条 let（语句、模式各 1）和一次读变量，再加上遍历时重新切的那一遍。
    assert_eq!(steps(READS, &format!("{READ} let ls = text.lines(); for l in ls {body}")), from_grains(direct + 3 * 64 + 1087));
    // 端口表不是切出来的，存起来再遍历不另外收。
    let ports = |head: &str, seq: &str| steps("sees ports", &format!("{head} for l in {seq} {{ if l.loopback() {{ {HIT} }} }} {PASS}"));
    assert_eq!(ports("let t = host::listeners();", "t"), ports("", "host::listeners()") + 3);
}

#[test]
fn splitting_each_line_again_is_still_linear() {
    for (max, m) in [("1K", 1u64 << 10), ("256K", 256 << 10)] {
        let body = format!(
            "let Ok(text) = fs::read(\"/etc/x\", max: {max}) else {{ return Finding::skipped(\"读不了\"); }};
             for line in text.lines() {{ for word in line.split(\" \") {{ if word == \"x\" {{ {HIT} }} }} }}
             {PASS}"
        );
        assert_eq!(steps(READS, &body), from_grains(6270 + 1860 * m), "{max}");
    }
}

/// 真是平方级的写法，算出来也是平方级的：每一行都把整个文件从头再切一遍。
#[test]
fn what_is_quadratic_is_counted_as_quadratic() {
    let body = |max: &str| {
        format!(
            "let Ok(text) = fs::read(\"/etc/x\", max: {max}) else {{ return Finding::skipped(\"读不了\"); }};
             for line in text.lines() {{ let Some(first) = text.lines().nth(0) else {{ continue; }}; if line == first {{ {HIT} }} }}
             {PASS}"
        )
    };
    let (small, big) = (steps(READS, &body("1K")), steps(READS, &body("16K")));
    // 每圈两次把 1K 扫一遍（lines 和 nth），1025 圈：至少 2 × 1024 × 1024 粒。
    assert!(small > 2 * 1024 * 1024 / 64, "{small}");
    // 文件大 16 倍，步数大 100 倍以上（小文件时线性的那部分还占一半）。
    assert!(big > small * 100, "{small} → {big}");
    // 循环变量不是直接拿来用，而是拆开用的时候，账不能摊，但还是有上界。
    let pair = format!("{READ} for line in text.lines() {{ let Some((key, value)) = line.split_once(\"=\") else {{ continue; }}; if key.trim() == \"a\" && value.is_empty() {{ {HIT} }} }} {PASS}");
    assert!(steps(READS, &pair) < 100_000);
}

/// 从文件里解析出来的数字什么值都可能；用 if 限住之后才能拿来当圈数。
#[test]
fn a_number_from_a_file_can_bound_a_loop_once_it_is_checked() {
    let with = |guarded: &str| steps(READS, &format!("{READ} {NUM} {guarded} {PASS}"));
    let round = |n: u64| n * 10;
    // 垫底的程序里 n 也得用一下：语句 1 + if 1 + 比较 3。
    let plain = with("if n == 0 { }") - 5;
    // 超出范围就离开，后面的代码里 n 在 0 到 100 之间。if：语句 1 + if 1 + || 1 + 两个比较 6 + 分支 4 = 13；for 的头 3。
    assert_eq!(with(&format!("if n < 0 || n > 100 {{ return Finding::skipped(\"太大\"); }} for i in 0..n {{ if i > 5 {{ {HIT} }} }}")) - plain, 13 + 3 + round(100));
    // 在范围里才进去。n 最大是 100：转 100 圈。
    assert_eq!(with(&format!("if n >= 0 && n <= 100 {{ for i in 0..n {{ if i > 5 {{ {HIT} }} }} }}")) - plain, 9 + 3 + round(100));
    assert_eq!(with(&format!("if n > 0 && n < 100 {{ for i in 0..n {{ if i > 5 {{ {HIT} }} }} }}")) - plain, 9 + 3 + round(99));
    // 数字写在左边、条件取反、和另一个值确定的变量比，都一样。
    assert_eq!(with(&format!("if 0 <= n && 100 >= n {{ for i in 0..n {{ if i > 5 {{ {HIT} }} }} }}")) - plain, 9 + 3 + round(100));
    assert_eq!(with(&format!("if !(n < 0 || n > 100) {{ for i in 0..n {{ if i > 5 {{ {HIT} }} }} }}")) - plain, 10 + 3 + round(100));
    assert_eq!(with(&format!("let top = 100; if n >= 0 && n <= top {{ for i in 0..n {{ if i > 5 {{ {HIT} }} }} }}")) - plain, 3 + 9 + 3 + round(100));
    // else 那一边是条件不成立的时候。
    assert_eq!(with(&format!("if n < 0 || n > 100 {{ }} else {{ for i in 0..n {{ if i > 5 {{ {HIT} }} }} }}")) - plain, 9 + 1 + 3 + round(100));
    // 等于一个数：就是那个数。
    assert_eq!(with(&format!("if n == 7 {{ for i in 0..n {{ if i > 5 {{ {HIT} }} }} }}")) - plain, 5 + 3 + round(7));
    // match 的分支条件也算。v 小于 10，最多转 9 圈；两个程序只差那个 for（头 3 步）。
    assert_eq!(steps(READS, &format!("{READ} match text.trim().parse_int() {{ Some(v) if v >= 0 && v < 10 => {{ for i in 0..v {{ if i > 5 {{ {HIT} }} }} }} _ => {{}} }} {PASS}")) - steps(READS, &format!("{READ} match text.trim().parse_int() {{ Some(v) if v >= 0 && v < 10 => {{}} _ => {{}} }} {PASS}")), 3 + round(9));
    // 限住之后，算术也能做了。
    assert!(worst(READS, &format!("{READ} {NUM} if n < 0 || n > 1000 {{ return Finding::skipped(\"太大\"); }} if n * 1000 + 1 > 5 {{ {HIT} }} {PASS}")).is_ok());
    assert!(worst(READS, &format!("{READ} {NUM} if n < 1 || n > 1000 {{ return Finding::skipped(\"太大\"); }} if 100 / n + 100 % n > 5 {{ {HIT} }} {PASS}")).is_ok());
    // 限制出了那个 if 就不算数了（没有离开的话）。
    assert!(refused(READS, &format!("{READ} {NUM} if n >= 0 && n <= 100 {{ }} for i in 0..n {{ if i > 5 {{ {HIT} }} }} {PASS}")).contains("算不出来"));
    // 同名的新变量是另一个变量。
    assert!(refused(READS, &format!("{READ} {NUM} if n < 0 || n > 100 {{ return Finding::skipped(\"太大\"); }} let Some(n) = text.lines().nth(1) else {{ {HIT} }}; let Some(n) = n.parse_int() else {{ {HIT} }}; for i in 0..n {{ if i > 5 {{ {HIT} }} }} {PASS}")).contains("算不出来"));
}

/// 可变的整数变量：直接赋的值和 `+=`、`-=` 累加算得出范围，别的算不出。
#[test]
fn counters_have_ranges() {
    let end = "if x > 3 { Finding::hit(\"多\") } else { Finding::pass() }";
    let ok = |body: &str| worst("", &format!("{body} {end}")).unwrap_or_else(|d| panic!("{body}\n{}", d.msg));
    let no = |body: &str| refused("", &format!("{body} {end}"));
    // 数数：最多加 10 次，x 在 0 到 10 之间，再乘一个不太大的数不会溢出。
    ok("let mut x = 0; for i in 0..10 { if i > 3 { x += 1; } } if x * 900_000_000_000_000_000 > 0 { return Finding::hit(\"有\"); }");
    assert!(no("let mut x = 0; for i in 0..11 { if i > 3 { x += 1; } } if x * 900_000_000_000_000_000 > 0 { return Finding::hit(\"有\"); }").contains("超出 Int 范围"));
    // 往下数、一次加好几个、反过来写，都行。
    ok("let mut x = 0; for i in 0..10 { if i > 3 { x -= 2; } } if 100 / (x - 1) > 0 { return Finding::hit(\"有\"); }");
    ok("let mut x = 5; for i in 0..10 { if i > 3 { x = 3 + x; } else { x = x - 1; } } if 100 / (x + 6) > 0 { return Finding::hit(\"有\"); }");
    assert!(no("let mut x = 5; for i in 0..10 { if i > 3 { x = 3 + x; } else { x = x - 1; } } if 100 / (x + 5) > 0 { return Finding::hit(\"有\"); }").contains("除数可能是 0"));
    // 循环套循环里的计数器：圈数乘起来。
    ok("let mut x = 0; for i in 0..1000 { for j in 0..1000 { if i > j { x += 1; } } } if x * 9_000_000_000_000 > 0 { return Finding::hit(\"有\"); }");
    assert!(no("let mut x = 0; for i in 0..1000 { for j in 0..1001 { if i > j { x += 1; } } } if x * 9_223_372_036_854 > 0 { return Finding::hit(\"有\"); }").contains("超出 Int 范围"));
    // 重新赋值：范围是各次赋的值合起来，再加上累加的。
    ok("let mut x = 0; for i in 0..10 { if i > 3 { x = 100; } else { x += 1; } } if x * 80_000_000_000_000_000 > 0 { return Finding::hit(\"有\"); }");
    assert!(no("let mut x = 0; for i in 0..10 { if i > 3 { x = 100; } else { x += 1; } } if x * 90_000_000_000_000_000 > 0 { return Finding::hit(\"有\"); }").contains("超出 Int 范围"));
    // 一个计数器累加另一个，也算得出；循环的圈数来自计数器，也算得出。
    ok("let mut a = 0; let mut x = 0; for i in 0..10 { if i > 3 { a += 1; x += a; } } for j in 0..x { if j > 3 { return Finding::hit(\"有\"); } }");
    ok("let mut a = 0; let mut b = 0; let mut x = 0; for i in 0..10 { if i > 3 { a += 1; b += a; x += b; } }");
    // 加的是循环变量，范围也是知道的。
    ok("let mut x = 0; for i in 0..10 { x += i; } if 100 / (x + 1) > 0 { return Finding::hit(\"有\"); }");
    // 加的是从表里读出来的数：端口号不超过 65535，最多 1024 项。
    assert!(worst("sees ports", &format!("let mut x = 0; for l in host::listeners() {{ x += l.port; }} if x * 100_000_000_000 > 0 {{ {HIT} }} {end}")).is_ok());
    // 乘出来的算不出范围：放进新变量里。
    assert!(no("let mut x = 1; x *= 2;").contains("超出 Int 范围"));
    ok("let x = 1; let x = x * 2;");
    // 算的时候溢出不溢出，看的是它在整个程序里的范围。
    assert!(no("let mut x = 9_223_372_036_854_775_800; for i in 0..10 { if i > 3 { x += 1; } }").contains("超出 Int 范围"));
    ok("let mut x = 9_223_372_036_854_775_800; for i in 0..3 { if i > 3 { x += 1; } }");
}

#[test]
fn arithmetic_that_cannot_go_wrong_is_allowed() {
    let ok = |contract: &str, body: &str| worst(contract, &format!("{body} {PASS}")).unwrap_or_else(|d| panic!("{body}\n{}", d.msg));
    // 除以写明的数字、取余数：什么值都可以。余数的范围由除数定。
    ok(READS, &format!("{READ} {NUM} if n / 2 > 5 || n % 7 + 1 > 3 || -(n % 7) > 3 || n / -2 > 5 {{ {HIT} }}"));
    ok(READS, &format!("{READ} {NUM} if 1000 / (n % 7 + 7) > 3 {{ {HIT} }}"));
    // 位运算不会溢出；两边都不是负数的时候结果也不大。
    ok(READS, &format!("{READ} {NUM} if n & 0o777 > 0 || n | 1 > 0 {{ {HIT} }}"));
    ok(READS, &format!("{READ} {NUM} if (n & 0o777) * 1_000_000_000_000_000 > 0 {{ {HIT} }}"));
    ok("stats \"/etc/x\"", &format!("let Ok(mode) = fs::mode(\"/etc/x\") else {{ return Finding::skipped(\"看不了\"); }}; if (mode & 0o022) * 1000 + (mode | 0o7000) * 1000 > 5 {{ {HIT} }}"));
    // 权限位、端口号、进程号都有范围。
    ok("stats \"/etc/x\"", &format!("let Ok(mode) = fs::mode(\"/etc/x\") else {{ return Finding::skipped(\"看不了\"); }}; if mode * 2_000_000_000_000_000 > 5 {{ {HIT} }}"));
    ok("sees ports", &format!("for l in host::listeners() {{ if l.port * 100_000_000_000_000 + 1 > 5 || 100 / (l.port + 1) > 3 {{ {HIT} }} }}"));
    ok("sees procs", &format!("for p in host::procs() {{ if p.pid * 4_000_000_000 > 5 {{ {HIT} }} }}"));
    assert!(refused("sees procs", &format!("for p in host::procs() {{ if p.pid * 5_000_000_000 > 5 {{ {HIT} }} }} {PASS}")).contains("超出 Int 范围"));
    assert!(refused("stats \"/etc/x\"", &format!("let Ok(mode) = fs::mode(\"/etc/x\") else {{ return Finding::skipped(\"看不了\"); }}; if 100 / mode > 5 {{ {HIT} }} {PASS}")).contains("除数可能是 0"));
    // 循环变量的范围就是循环的范围。
    ok("", &format!("for i in 1..10 {{ if 100 / i > 3 || i * 1_000_000_000_000_000_000 > 3 {{ {HIT} }} }}"));
    assert!(refused("", &format!("for i in 0..10 {{ if 100 / i > 3 {{ {HIT} }} }} {PASS}")).contains("除数可能是 0"));
    // 两个分支给出的数：范围合起来。
    ok("", &format!("let a = 1; let b = if a > 0 {{ 10 }} else {{ 20 }}; if 100 / (b - 9) > 3 {{ {HIT} }}"));
    assert!(refused("", &format!("let a = 1; let b = if a > 5 {{ 10 }} else {{ 20 }}; if 100 / (b - 10) > 3 {{ {HIT} }} {PASS}")).contains("除数可能是 0"));
}

#[test]
fn memory_is_the_sum_of_what_can_be_read() {
    let read = |path: &str, var: &str, max: &str| format!("let Ok({var}) = fs::read(\"{path}\", max: {max}) else {{ return Finding::skipped(\"读不了\"); }};");
    let bytes = |contract: &str, body: &str| worst(contract, body).unwrap().bytes;
    assert_eq!(bytes("", PASS), 0);
    assert_eq!(bytes("sees ports", &format!("for l in host::listeners() {{ if l.loopback() {{ {HIT} }} }} {PASS}")), 0);
    assert_eq!(bytes(READS, &format!("{} if a.is_empty() {{ {HIT} }} {PASS}", read("/etc/x", "a", "3000"))), 3000);
    // 两次读取加起来；两个分支里各读一次也是加起来（读进来的内容活到检查结束，这里不去分辨走的是哪一支）。
    assert_eq!(bytes("reads \"/etc/x\", \"/etc/y\"", &format!("{} {} if a.is_empty() && b.is_empty() {{ {HIT} }} {PASS}", read("/etc/x", "a", "1K"), read("/etc/y", "b", "64K"))), 65 << 10);
    // 在循环里读：转几圈算几份。
    assert_eq!(bytes(READS, &format!("for i in 0..5 {{ for j in 0..4 {{ {} if a.is_empty() && i > j {{ {HIT} }} }} }} {PASS}", read("/etc/x", "a", "1K"))), 20 << 10);
    assert_eq!(bytes("reads \"/etc/x\" sees ports", &format!("for l in host::listeners() {{ {} if a.is_empty() && l.loopback() {{ {HIT} }} }} {PASS}", read("/etc/x", "a", "1K"))), 1024 << 10);
}

#[test]
fn the_contract_must_state_the_limits_and_they_must_hold() {
    let body = format!("{READ} if text.is_empty() {{ {HIT} }} {PASS}");
    let check = |contract: &str| check_source(&program(contract, &body), None).map(|(_, card, bounds)| (wye_bounds::line(&card, &bounds), wye_bounds::card(&card, &bounds))).map_err(|d| d.msg);
    // 最坏正好 100 步、读进 1 KB。
    let (line, card) = check("reads \"/etc/x\" budget steps 100, bytes 1K total").unwrap();
    assert_eq!(line, "读 /etc/x；3 种结论；最坏 100 步（预算 100）；读进 1 KB（预算 1 KB）；一定终止");
    assert!(card.ends_with("\n上限（已核对：最坏情况也不会超过）\n  步数：最坏 100 步，预算 100 步\n  内存：最多读进 1 KB 文件内容，预算 1 KB\n  一定终止：循环都有上界；不会除以零，算术不会溢出\n"), "{card}");
    assert!(!card.contains("还没有核对"));
    // 预算可以宽。
    let (line, _) = check("reads \"/etc/x\" budget bytes 1M, steps 5000 total").unwrap();
    assert_eq!(line, "读 /etc/x；3 种结论；最坏 100 步（预算 5,000）；读进 1 KB（预算 1 MB）；一定终止");
    // 不能窄，也不能不写。
    assert_eq!(check("reads \"/etc/x\" budget steps 99, bytes 1K total").unwrap_err(), "最坏要 100 步，契约只给了 99 步");
    assert_eq!(check("reads \"/etc/x\" budget steps 100, bytes 1023 total").unwrap_err(), "最多要读进 1 KB 文件内容，契约只给了 1,023 字节");
    assert_eq!(check("reads \"/etc/x\" budget bytes 1K total").unwrap_err(), "契约里没有写步数预算");
    assert_eq!(check("reads \"/etc/x\" budget steps 100 total").unwrap_err(), "契约里没有写内存预算");
    assert_eq!(check("reads \"/etc/x\" budget steps 100, bytes 1K").unwrap_err(), "契约里没有写 total");
    assert_eq!(check("reads \"/etc/x\" total").unwrap_err(), "契约里没有写步数预算");
    // 先报权限的错，再报预算的错。
    assert!(check("budget steps 100, bytes 1K total").unwrap_err().contains("契约里没有声明"));
    // 不读文件的检查不用写 bytes；写了也行，卡片上照实说。
    let plain = |contract: &str| check_source(&program(contract, PASS), None).map(|(_, card, bounds)| wye_bounds::line(&card, &bounds)).map_err(|d| d.msg);
    assert_eq!(plain("budget steps 1 total").unwrap(), "什么都不碰；1 种结论；最坏 1 步（预算 1）；不读文件；一定终止");
    assert_eq!(plain("budget steps 1, bytes 1K total").unwrap(), "什么都不碰；1 种结论；最坏 1 步（预算 1）；不读文件（预算 1 KB）；一定终止");
    // 没写预算时，报错里给出该写多少。
    let hint = check_source(&program("reads \"/etc/x\" total", &body), None).unwrap_err().hint.unwrap();
    assert_eq!(hint, "这项检查最坏要 100 步。在契约里加上：budget steps 100");
    let hint = check_source(&program("reads \"/etc/x\" budget steps 100 total", &body), None).unwrap_err().hint.unwrap();
    assert_eq!(hint, "这项检查最多读进 1 KB 文件内容。在 budget 里加上：bytes 1K");
}

/// 可变的变量里放的文字、一串值，按“程序里最长的文字”算：它随时可能被换成别的。
#[test]
fn mutable_text_is_as_long_as_anything_in_the_program() {
    let keep = |max: &str| steps(READS, &format!("let Ok(text) = fs::read(\"/etc/x\", max: {max}) else {{ return Finding::skipped(\"读不了\"); }}; let mut last = \"\"; for line in text.lines() {{ last = line; }} if last.starts_with(\"x\") {{ {HIT} }} {PASS}"));
    // 最后那次 starts_with 按整个文件的长度收：文件上限大 1K，它多收 16 步；另外循环和读取各自也跟着变大。
    let (small, big) = (keep("1K"), keep("2K"));
    assert!(big - small >= 16 + 16 + 16 + 1024 * 4, "{small} → {big}");
    // 没有读文件时，最长的就是进程名的上限 64 字节：63 + 64 + 1 粒，正好 2 步。
    // let 3；if：语句 1 + if 1 + 调用 1 + 变量 1 + 文字 1 + 扫 2 + 分支 4；最后 1。
    assert_eq!(steps("", &format!("let mut s = \"ab\"; if s.starts_with(\"x\") {{ {HIT} }} {PASS}")), 3 + 11 + 1);
}
