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

/// 同上；给里面有个变量也叫 `program` 的测试用。
fn program_text(contract: &str, body: &str) -> String {
    program(contract, body)
}

/// 只算最坏情况，不和预算比。
fn worst(contract: &str, body: &str) -> Result<Measured, Diag> {
    proved("", contract, body).map(|(measured, _)| measured)
}

/// 走到预算这一层，和 `check_source` 一样先找一遍理由。给出最坏情况，和带着理由的程序。
fn proved(fns: &str, contract: &str, body: &str) -> Result<(Measured, wye_core::ir::Program), Diag> {
    let text = format!("{fns} {}", program(contract, body));
    let mut core = wye_types::check_source(&text).unwrap_or_else(|d| panic!("{text}\n前两层就没过：{}", d.msg));
    wye_perms::check(&core).unwrap_or_else(|d| panic!("{text}\n权限没过：{}", d.msg));
    wye_bounds::prove(&mut core)?;
    Ok((measure(&core)?, core))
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
    proved(fns, contract, body).map(|(measured, _)| measured)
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

/// 公理（S16）：函数体在程序外面，账是照它自己写的数记的——调用 1 步、各个参数照算、再加公理说的那么多步，
/// 和给它的文字有多长没有关系。它交出来的值，只知道契约里保证的；给它的参数，每一处都要满足它的要求。
#[test]
fn an_axiom_costs_what_it_says() {
    let probe = |axioms: &str, max: u64, body: &str| {
        let text = format!("{axioms} probe p(a: Str max {max}) -> Int {{ {body} }}");
        let mut core = wye_types::check_source(&text).unwrap_or_else(|d| panic!("{text}\n{}", d.msg));
        wye_bounds::prove(&mut core)?;
        measure(&core).map(|m| (m, core.proofs.len(), text))
    };
    let steps = |axioms: &str, max: u64, body: &str| probe(axioms, max, body).unwrap_or_else(|d| panic!("{body}\n{}", d.msg)).0.steps;
    let port = "axiom fn port(t: Str max 4K) -> Int ensures result >= 0 && result <= 65535 budget steps 50;";
    // 调用 1 + 参数 1 + 公理说的 50。给的文字多长都是这个数：公理不按字节收。
    assert_eq!(steps(port, 64, "port(a)"), 2 + 50);
    assert_eq!(steps(port, 4096, "port(a)"), 2 + 50);
    assert_eq!(steps(&port.replace("steps 50", "steps 1_000_000"), 64, "port(a)"), 2 + 1_000_000);
    // 调用两次收两次：加 1 + 两次各 52。
    assert_eq!(steps(port, 64, "port(a) + port(a)"), 1 + 2 * 52);
    // 在循环里每圈都收。for 1、调用 1、变量 1、最后的 0 一共 4 步；切一遍扫 64 字节（63 + 64 粒）；
    // 一圈是 圈 1、模式 1、if 1、比较 1、调用 1、参数 1、数字 1，再加公理的 50：57 步。64 字节最多切出 65 段。
    assert_eq!(steps(port, 64, "for l in a.lines() { if port(l) > 9 { } } 0"), from_grains((3 + 1) * 64 + (63 + 64) + 65 * 57 * 64));

    // 交出来的数照保证的范围算：0 到 65535 加 1 不会溢出。加 1、调用 1、参数 1、公理 50、数字 1。
    assert_eq!(steps(port, 64, "port(a) + 1"), 4 + 50);
    // 没有保证的，什么数都可能：接着算就被拒。
    let bare = port.replace(" ensures result >= 0 && result <= 65535", "");
    assert_eq!(steps(&bare, 64, "port(a)"), 2 + 50);
    assert_eq!(probe(&bare, 64, "port(a) + 1").unwrap_err().msg, "这里可能算出超出 Int 范围的数");
    // 保证的范围也拿去算圈数：多保证 7，就多 7 圈，一圈 2 步（圈 1、模式 1）。
    let small = |top: u32| format!("axiom fn small(t: Str max 64) -> Int ensures result >= 0 && result <= {top} budget steps 9;");
    assert_eq!(steps(&small(10), 64, "for _ in 0..small(a) { } 0") - steps(&small(3), 64, "for _ in 0..small(a) { } 0"), 7 * 2);

    // 给的参数不满足要求：错报在那个参数上，说的是“公理”。
    let half = "axiom fn half(n: Int) -> Int requires n >= 0 && n <= 10 budget steps 5;";
    assert_eq!(steps(half, 64, "if a.is_empty() { half(10) } else { half(0) }"), 1 + 2 + 1 + 2 + 5);
    let (d, text) = (probe(half, 64, "if a.is_empty() { half(11) } else { 0 }").unwrap_err(), format!("{half} probe p(a: Str max 64) -> Int {{ if a.is_empty() {{ half(11) }} else {{ 0 }} }}"));
    assert_eq!(d.msg, "公理 `half` 要求参数 `n` 是 0 到 10 之间的数，这里给的可能是 11");
    assert!(d.hint.as_deref().unwrap().contains("改公理上的 requires"), "{:?}", d.hint);
    assert_eq!((d.span.start as usize, d.via), (text.find("11)").unwrap(), None));
    // 给的文字可能比它收得了的长。
    let d = probe(&port.replace("max 4K", "max 16"), 64, "port(a)").unwrap_err();
    assert_eq!(d.msg, "公理 `port` 的参数 `t` 最长 16 字节，这里给的文字可能有 64 字节");
    assert!(probe(&port.replace("max 4K", "max 16"), 16, "port(a)").is_ok());

    // 契约里的关系：要求的那一条靠理由核对（n 和 n + 1 各自的范围是搭着的），保证的那两条在后面当已知用——
    // m 夹在 n 和 n + 1 中间，所以 m - n 不会溢出。一共带着 3 条理由。
    // 头一句：语句 1、模式 1、match 1、调用 1、变量 1、三个模式节点 3、条件 7、最贵的那一支 1，一共 16 步，外加 parse_int 扫的 63 + 64 粒；
    // 第二句：语句 1、模式 1、调用 1、参数 1 + 3、公理 5，一共 12 步；最后的减法 3 步。
    let between = "axiom fn between(lo: Int, hi: Int) -> Int requires lo <= hi ensures result >= lo && result <= hi budget steps 5;";
    let narrowed = "let n = match a.parse_int() { Some(n) if n >= 0 && n <= 9 => n, _ => 0 };";
    let (m, proofs, _) = probe(between, 64, &format!("{narrowed} let m = between(n, n + 1); m - n")).unwrap();
    assert_eq!((m.steps, proofs), (from_grains((16 + 12 + 3) * 64 + 63 + 64), 3));
    // 反着给，要求就不成立。
    let d = probe(between, 64, &format!("{narrowed} let m = between(n + 1, n); m - n")).unwrap_err();
    assert_eq!(d.msg, "公理 `between` 要求 lo <= hi，这里给的参数看不出满足这一条");
    assert!(d.hint.as_deref().unwrap().contains("改公理上的 requires"), "{:?}", d.hint);
    // 去掉保证，后面的减法就没有依据了。
    assert!(probe(&between.replace(" ensures result >= lo && result <= hi", ""), 64, &format!("{narrowed} let m = between(n, n + 1); m - n")).is_err());
}

/// 公理交出来的文字（S17）：照它写的最长多少算，和给它的文字多长没有关系；说不出是从哪里切出来的，所以每扫一次都照这个数收。
#[test]
fn text_from_an_axiom_is_as_long_as_it_says() {
    let steps = |axioms: &str, max: u64, body: &str| {
        let text = format!("{axioms} probe p(a: Str max {max}) -> Bool {{ {body} }}");
        let mut core = wye_types::check_source(&text).unwrap_or_else(|d| panic!("{text}\n{}", d.msg));
        wye_bounds::prove(&mut core).unwrap();
        measure(&core).unwrap_or_else(|d| panic!("{text}\n{}", d.msg)).steps
    };
    let head = |max: u64| format!("axiom fn head(t: Str max 4K) -> Str max {max} budget steps 50;");
    // 看是不是空的不用扫：方法 1、调用 1、参数 1、公理 50。
    assert_eq!(steps(&head(8), 64, "head(a).is_empty()"), 3 + 50);
    // 比开头要扫：方法 1、调用 1、参数 1、文字 1、公理 50，再加扫的 63 + 8 + 1 粒。给它的文字多长都是这个数。
    assert_eq!(steps(&head(8), 64, "head(a).starts_with(\"x\")"), from_grains(54 * 64 + 63 + 8 + 1));
    assert_eq!(steps(&head(8), 4096, "head(a).starts_with(\"x\")"), from_grains(54 * 64 + 63 + 8 + 1));
    // 它说得长，扫的就多。
    assert_eq!(steps(&head(640), 64, "head(a).starts_with(\"x\")"), from_grains(54 * 64 + 63 + 640 + 1));
    // 在循环里每圈都照最长的收，不摊：for 1、调用 1、变量 1、最后的 true 1；切一遍 63 + 64 粒；
    // 一圈是 圈 1、模式 1、if 1、方法 1、调用 1、参数 1、文字 1、公理 50，一共 57 步，再加扫的 63 + 8 + 1 粒。最多 65 圈。
    assert_eq!(steps(&head(8), 64, "for l in a.lines() { if head(l).starts_with(\"x\") { } } true"), from_grains(4 * 64 + 63 + 64 + 65 * (57 * 64 + 63 + 8 + 1)));
    // 装在 Option、元组里的也照这个数。
    let host = "axiom fn host(t: Str max 4K) -> Option<(Str, Int)> max 16 budget steps 50;";
    // match 1、调用 1、参数 1、公理 50；Some 那一支：模式 4（Some、元组、两个名字）、&& 1、方法 1、变量 1、文字 1、比较 3，扫 63 + 16 + 1 粒；None 那一支的模式 1（两支的模式都要对）。
    assert_eq!(steps(host, 64, "match host(a) { Some((name, port)) => name.starts_with(\"x\") && port > 0, None => false }"), from_grains((53 + 4 + 7 + 1) * 64 + 63 + 16 + 1));

    // 可变的变量里的文字按“程序里最长的文字”算：公理交出来的也算在里面。
    // 说最长 640 的比说最长 8 的（那时最长的是探针的参数，64 字节）多扫 576 字节，正好 9 步。
    let kept = |max: u64| steps(&head(max), 64, "let mut t = \"\"; t = head(a); t.starts_with(\"x\")");
    assert_eq!(kept(640) - kept(8), 9);
    assert_eq!(kept(64), kept(8));
    // 带契约的函数单独核对：它里面最长的文字，也要把它调用的公理交出来的算进去。
    let inside = |max: u64| steps(&format!("{} fn first(t: Str max 64) -> Bool {{ let mut s = \"\"; s = head(t); s.starts_with(\"x\") }}", head(max)), 64, "first(a)");
    assert_eq!(inside(640) - inside(8), 9);
    // 不带契约的函数在调用的地方算，也一样。
    let plain = |max: u64| steps(&format!("{} fn first(t: Str) -> Bool {{ let mut s = \"\"; s = head(t); s.starts_with(\"x\") }}", head(max)), 64, "first(a)");
    assert_eq!(plain(640) - plain(8), 9);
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
    // 乘出来的算不出范围：放进新变量里。乘之前是几要是一眼看得出来（刚赋的值），那就算得出来——见后面说关系的那一条。
    assert!(no("let mut x = 1; for i in 0..3 { if i > 1 { x *= 2; } }").contains("超出 Int 范围"));
    ok("let mut x = 1; x *= 2;");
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

/// 两个从文件里来的数，各自什么都可能。
const TWO: &str = "let Some((a, b)) = text.split_once(\" \") else { return Finding::skipped(\"格式不对\"); }; let Some(lo) = a.trim().parse_int() else { return Finding::skipped(\"不是数字\"); }; let Some(hi) = b.trim().parse_int() else { return Finding::skipped(\"不是数字\"); };";
const LEAVE: &str = "return Finding::skipped(\"不合适\");";
/// `lo` 限在 0 到 1000 之间（为的是后面 `lo + 10` 不溢出）：语句 1 + if 1 + || 1 + 两个比较 6 + 分支 4 = 13 步。
const LOW: &str = "if lo < 0 || lo > 1000 { return Finding::skipped(\"不合适\"); }";

/// 范围一次只说一个变量。两个数各自多大不知道、只知道相差多少的时候，靠的是它们之间的关系：
/// 条件里的比较、`let x = 式子` 都记下来，算不出来的地方从里面找理由。理由挂在程序上，核对的时候照着它算。
#[test]
fn a_difference_between_two_numbers_can_bound_a_loop() {
    use wye_core::ir::What;
    let with = |rest: &str| steps(READS, &format!("{READ} {TWO} {rest} {PASS}"));
    let proofs = |rest: &str| proved("", READS, &format!("{READ} {TWO} {rest} {PASS}")).unwrap_or_else(|d| panic!("{rest}\n{}", d.msg)).1.proofs;
    let round = |n: u64| n * 10;
    // 垫底的程序里两个数也得用一下：语句 1 + if 1 + 比较 3。
    let plain = with("if lo == hi { }") - 5;
    let looped = format!("for i in lo..hi {{ if i > 5 {{ {HIT} }} }}");

    // hi 不比 lo 小、不比 lo + 10 大：右边那个比较多出一个加法，是 5 个节点，整个 if 15 步。hi 自己的范围还是什么都可能。
    // for 的头 3 步；圈数是 hi - lo，不超过 10。
    let near = format!("{LOW} if hi < lo || hi > lo + 10 {{ {LEAVE} }}");
    assert_eq!(with(&format!("{near} {looped}")) - plain, 13 + 15 + 3 + round(10));
    // 到这里记下的关系依次是 lo >= 0、lo <= 1000、hi >= lo、hi <= lo + 10。理由有三条，都挂在 `hi` 上：
    // 它不超过 1010（用最后那一条：hi <= lo + 10，lo 最大 1000）、不小于 0（用 hi >= lo）——循环变量的范围靠这两条；
    // 两头相差不超过 10（还是最后那一条）——圈数靠这一条，光看两头的范围是 1010 圈。
    let found = proofs(&format!("{near} {looped}"));
    assert_eq!(found.iter().map(|p| (p.what, p.mu, p.terms.clone())).collect::<Vec<_>>(), [(What::Upper, 1, vec![(3, 1)]), (What::Lower, 1, vec![(2, 1)]), (What::Span, 1, vec![(3, 1)])]);
    assert!(found.iter().all(|p| p.node == found[0].node));
    // 只看范围就算得出来的程序，一条理由都不带。
    assert!(proofs(&format!("{LOW} for i in 0..lo {{ if i > 5 {{ {HIT} }} }} if hi == 0 {{ }}")).is_empty());

    // 两个数相等：一圈都不转。lo 不用限——没有拿它去算。if：语句 1 + if 1 + 比较 3 + 分支 4。
    assert_eq!(with(&format!("if hi != lo {{ {LEAVE} }} {looped}")) - plain, 9 + 3);
    // 在条件成立的那一支里。外面的 if：语句 1 + if 1 + && 1 + 两个比较 6；里面的是那个块交出来的值：if 1 + && 1 + 比较 3 + 5。
    assert_eq!(with(&format!("if lo >= 0 && lo <= 1000 {{ if hi >= lo && hi <= lo + 20 {{ {looped} }} }}")) - plain, 9 + 10 + 3 + round(20));
    // 先把差算出来放进变量。let：语句 1 + 模式 1 + 减法 3。减法不会溢出、差在 0 到 10 之间，也是靠关系说明的：上下各一条理由。
    let width = format!("{near} let width = hi - lo; for i in 0..width {{ if i > 5 {{ {HIT} }} }}");
    assert_eq!(with(&width) - plain, 13 + 15 + 5 + 3 + round(10));
    assert_eq!(proofs(&width).iter().map(|p| p.what).collect::<Vec<_>>(), [What::Upper, What::Lower]);
    // 乘了数字的也行。两个比较是 5 和 7 个节点：语句 1 + if 1 + || 1 + 12 + 分支 4 = 19；for 的头：语句 1 + 乘法 3 + hi 1。
    assert_eq!(with(&format!("{LOW} if hi < lo * 2 || hi > lo * 2 + 10 {{ {LEAVE} }} for i in lo * 2..hi {{ if i > 5 {{ {HIT} }} }}")) - plain, 13 + 19 + 5 + round(10));
    // 隔着一个变量：mid 是 lo + 3，hi 不超过 mid + 4，合起来 hi - lo 不超过 7。let 5 步，if 15 步。
    assert_eq!(with(&format!("{LOW} let mid = lo + 3; if hi < mid || hi > mid + 4 {{ {LEAVE} }} {looped}")) - plain, 13 + 5 + 15 + 3 + round(7));

    // 只说了 hi 不比 lo 小：差多少还是不知道。
    assert!(refused(READS, &format!("{READ} {TWO} {LOW} if hi < lo {{ {LEAVE} }} {looped} {PASS}")).contains("算不出来"));
    // 关系出了那个 if 就不算数了（没有离开的话）。
    assert!(refused(READS, &format!("{READ} {TWO} {LOW} if hi >= lo && hi <= lo + 10 {{ }} {looped} {PASS}")).contains("算不出来"));
    // 关系只用来说明“算不出来的地方其实没事”，不替别的检查开脱：lo 没限住，lo + 10 照样可能溢出。
    assert!(refused(READS, &format!("{READ} {TWO} if hi < lo || hi > lo + 10 {{ {LEAVE} }} {looped} {PASS}")).contains("超出 Int 范围"));
    // `a || b` 里只有 a 不成立才去算 b：算 hi - lo 的时候已经知道 hi 不比 lo 小。步数和上面 `near` 那一种一样。
    assert_eq!(with(&format!("{LOW} if hi < lo || hi - lo > 10 {{ {LEAVE} }} {looped}")) - plain, 13 + 15 + 3 + round(10));
    // `a && b` 里只有 a 成立才去算 b。语句 1 + if 1 + && 1 + 两个比较 3 + 5 + 分支 4。
    assert_eq!(with(&format!("{LOW} if lo <= hi && hi - lo <= 10 {{ {LEAVE} }}")) - plain, 13 + 15);
    // 方向反了就不行：`a || b` 的 b 是在 a 不成立的时候算的，那时候 hi 比 lo 小，差可以小到装不下。
    assert!(refused(READS, &format!("{READ} {TWO} {LOW} if lo <= hi || hi - lo <= 10 {{ {LEAVE} }} {PASS}")).contains("超出 Int 范围"));
    // 左边知道的事出了这个 `&&` 就不算数了。
    assert!(refused(READS, &format!("{READ} {TWO} {LOW} if (lo <= hi && hi - lo <= 10) || hi - lo > 20 {{ {LEAVE} }} {PASS}")).contains("超出 Int 范围"));
    // 除数也一样：左边说了它比 0 大，右边才除。语句 1 + if 1 + && 1 + 比较 3 + (除法 3 + 比较 2) + 分支 4。
    assert_eq!(with(&format!("if lo > 0 && 100 / lo > 3 {{ {LEAVE} }} if hi == 0 {{ }}")) - plain, 15 + 5); // 后面那个用一下 hi 的 if 是 5 步
    assert!(refused(READS, &format!("{READ} {TWO} if lo > 0 || 100 / lo > 3 {{ {LEAVE} }} if hi == 0 {{ }} {PASS}")).contains("除数"));
    assert!(worst(READS, &format!("{READ} {TWO} {LOW} if hi < lo {{ {LEAVE} }} if hi > lo + 10 {{ {LEAVE} }} if hi - lo > 5 {{ {HIT} }} {PASS}")).is_ok());
}

/// 契约里可以写参数之间的关系、结果和参数之间的关系。调用的地方要看得出这一次给的参数满足要求；
/// 函数里每个交出值的地方要看得出满足保证。看不出来就拒，错报在看不出来的那个地方。
#[test]
fn a_contract_can_relate_its_parameters_and_its_result() {
    use wye_core::ir::What;
    let between = "fn between(n: Int, lo: Int, hi: Int) -> Int requires lo <= hi ensures result >= lo && result <= hi { if n < lo { return lo; } if n > hi { return hi; } n }";
    // 函数体 17 步：两个 if 各 8（语句 1、if 1、比较 3、离开的那一支 3），最后的 n 1。
    // 语句 1 + if 1 + 比较 1 + 调用 1 + 三个参数 3 + 函数体 17 + 数字 1；结论 1。
    let (measured, program) = proved(between, "", &format!("if between(7, 1, 9) == 7 {{ }} {PASS}")).unwrap_or_else(|d| panic!("{}", d.msg));
    assert_eq!(measured.steps, 25 + 1);
    // 函数里三处交出值，每处两条保证：六条理由。调用的地方 1 <= 9 光看数字就成立，不用理由。
    assert_eq!(program.proofs.iter().map(|p| p.what).collect::<Vec<_>>(), [What::Ensures(0), What::Ensures(1), What::Ensures(0), What::Ensures(1), What::Ensures(0), What::Ensures(1)]);

    // 给的是两个只知道关系的数：调用的地方多一条理由（lo <= lo + 10），交回来的数和 lo 相差不超过 10，又是一条。
    // 比垫底的程序多：LOW 13 + let（语句 1、模式 1、调用 1、参数 1 + 1 + 3、函数体 17）25 + for 的头 3 + 十圈。
    let with = |fns: &str, rest: &str| proved(fns, READS, &format!("{READ} {TWO} {rest} {PASS}"));
    let plain = with("", "if lo == hi { }").unwrap().0.steps - 5;
    let (measured, program) = with(between, &format!("{LOW} let c = between(hi, lo, lo + 10); for i in lo..c {{ if i > 5 {{ {HIT} }} }}")).unwrap_or_else(|d| panic!("{}", d.msg));
    assert_eq!(measured.steps - plain, 13 + 25 + 3 + 10 * 10);
    // 调用的地方一条；`c` 上三条（不超过 1010、不小于 0、和 lo 相差不超过 10），和上一条测试里的 `hi` 一样。
    assert_eq!(program.proofs.len(), 6 + 1 + 3);
    assert_eq!(program.proofs.iter().filter(|p| !matches!(p.what, What::Ensures(_))).map(|p| p.what).collect::<Vec<_>>(), [What::Requires(0), What::Upper, What::Lower, What::Span]);

    // 两个不知道谁大谁小的数：错报在这一次调用上，改法里是该先判断的那句话。
    let body = format!("{READ} {TWO} if between(7, lo, hi) == 7 {{ }} {PASS}");
    let d = with_fns(between, READS, &body).unwrap_err();
    assert_eq!(d.msg, "函数 `between` 要求 lo <= hi，这里给的参数看不出满足这一条");
    assert!(d.hint.as_deref().unwrap().contains("if lo <= hi {"), "{:?}", d.hint);
    let text = format!("{between} {}", program_text(READS, &body));
    assert_eq!((d.span.start as usize, d.via), (text.find("between(7, lo, hi)").unwrap(), None));
    assert!(with_fns(between, READS, &format!("{READ} {TWO} if lo > hi {{ {LEAVE} }} if between(7, lo, hi) == 7 {{ }} {PASS}")).is_ok());
    // 数字就不满足的，也是这句话。
    assert_eq!(with_fns(between, "", &format!("if between(7, 9, 1) == 7 {{ }} {PASS}")).unwrap_err().msg, "函数 `between` 要求 lo <= hi，这里给的参数看不出满足这一条");

    // 保证守不住：错报在交出值的那个地方。
    let above = "fn above(n: Int) -> Int requires n >= 0 && n <= 100 ensures result > n { n }";
    let d = with_fns(above, "", &format!("if above(3) == 4 {{ }} {PASS}")).unwrap_err();
    assert_eq!(d.msg, "函数 `above` 保证 n + 1 <= result，这里交出来的值看不出满足这一条");
    assert_eq!((d.span.start as usize, d.via), (above.find("{ n }").unwrap() + 2, None));
    assert!(with_fns(&above.replace("{ n }", "{ n + 1 }"), "", &format!("if above(3) == 4 {{ }} {PASS}")).is_ok());
    // 提前离开的那一处也要守。
    let d = with_fns(&between.replace("return lo;", "return n;"), "", &format!("if between(7, 1, 9) == 7 {{ }} {PASS}")).unwrap_err();
    assert_eq!(d.msg, "函数 `between` 保证 lo <= result，这里交出来的值看不出满足这一条");

    // 保证里写了结果和参数的关系，调用的地方就能接着用：twice 交出来的正好是 n + n，
    // 所以给它不超过 50 的数、把结果放进变量，再交给它一次是可以的。不写这条保证的话，只知道它交出 0 到 200。
    let twice = "fn twice(n: Int) -> Int requires n >= 0 && n <= 100 ensures result == n + n { n + n }";
    let four = "fn four(n: Int) -> Int requires n >= 0 && n <= 50 { let a = twice(n); twice(a) }";
    assert!(with_fns(&format!("{twice} {four}"), "", &format!("if four(1) > 0 {{ }} {PASS}")).is_ok());
    let d = with_fns(&format!("{} {four}", twice.replace(" ensures result == n + n", "")), "", &format!("if four(1) > 0 {{ }} {PASS}")).unwrap_err();
    assert_eq!(d.msg, "函数 `twice` 要求参数 `n` 是 0 到 100 之间的数，这里给的可能是 0 到 200 之间的数");
}

/// 理由是找出来的，不是可信的：核对的时候照着它做一遍乘法和加法，对不上就不算数。
/// 带着理由的程序是另一个程序——理由改了、多了、挂错了地方，都要看得出来。
#[test]
fn a_proof_is_checked_not_trusted() {
    use wye_core::ir::{Proof, What};
    let body = format!("{READ} {TWO} {LOW} if hi < lo || hi > lo + 10 {{ {LEAVE} }} for i in lo..hi {{ if i > 5 {{ {HIT} }} }} {PASS}");
    let (measured, program) = proved("", READS, &body).unwrap();
    // 见 `a_difference_between_two_numbers_can_bound_a_loop`：hi 不超过 1010、不小于 0、和 lo 相差不超过 10。
    assert_eq!(program.proofs.iter().map(|p| p.what).collect::<Vec<_>>(), [What::Upper, What::Lower, What::Span]);
    let with = |edit: &dyn Fn(&mut Vec<Proof>)| {
        let mut changed = program.clone();
        edit(&mut changed.proofs);
        measure(&changed).map(|m| m.steps).map_err(|d| d.msg)
    };
    assert_eq!(with(&|_| {}), Ok(measured.steps));
    // 两边同乘 2，说的是同一回事。
    assert_eq!(with(&|p| (p[2].mu, p[2].terms[0].1) = (2, 2)), Ok(measured.steps));
    // 说圈数的那一条拿掉、不用任何关系、换一条关系（hi >= lo）、乘数不对：减完以后还剩着没有范围的变量，估不出数来。
    // 圈数就只能照两头的范围算：0 到 1010，多出一千圈，每圈 10 步。
    for (what, edit) in [
        ("拿掉", (&|p: &mut Vec<Proof>| _ = p.pop()) as &dyn Fn(&mut Vec<Proof>)),
        ("不用任何关系", &|p| p[2].terms.clear()),
        ("换一条关系", &|p| p[2].terms[0].0 = 2),
        ("乘数大了", &|p| p[2].terms[0].1 = 2),
        ("式子乘了 3", &|p| p[2].mu = 3),
    ] {
        assert_eq!(with(edit), Ok(measured.steps + 1000 * 10), "{what}");
    }
    // 反过来，说 hi 不超过 1010 的那一条没有了：圈数还有“相差不超过 10”管着，步数不变。
    assert_eq!(with(&|p| _ = p.remove(0)), Ok(measured.steps));
    // 两条都没有，圈数就算不出来了。
    assert!(with(&|p| p.retain(|q| q.what == What::Lower)).unwrap_err().contains("算不出来"));
    assert!(with(&|p| p.clear()).unwrap_err().contains("算不出来"));
    // 写得不成样子的：乘数是 0，用到一条还没有的关系。
    assert!(with(&|p| p[2].mu = 0).unwrap_err().contains("理由用不上"));
    assert!(with(&|p| p[0].terms[0].1 = 0).unwrap_err().contains("理由用不上"));
    assert!(with(&|p| p[1].terms[0].0 = 4).unwrap_err().contains("理由用不上"));
    // 多出来的：没有哪里会去查它。重复的、指到程序外面的：整张表不成样子。
    assert_eq!(with(&|p| p.push(Proof { what: What::Requires(0), ..p[2].clone() })).unwrap_err(), "程序带着一条用不上的理由");
    assert!(with(&|p| p.push(p[2].clone())).unwrap_err().contains("理由不成样子"));
    assert!(with(&|p| p.swap(0, 1)).unwrap_err().contains("理由不成样子"));
    assert!(with(&|p| p.push(Proof { node: u32::MAX, ..p[2].clone() })).unwrap_err().contains("理由不成样子"));
}

/// 可变的整数变量本来不进关系。不算它们过不了的程序，再试一次“算上”：提到它的关系到它下一次被赋值为止。
#[test]
fn a_mutable_variable_can_be_in_a_relation_until_it_is_assigned() {
    use wye_core::ir::What;
    let run = |body: &str| proved("", READS, &format!("{READ} {NUM} {body} {PASS}"));
    let plain = run("if n == 0 { }").unwrap().0.steps - 5;
    // 老办法过得了的，还是老样子：不算可变的变量，一条理由都不带。
    let (_, program) = run("let mut x = 0; for i in 0..10 { if i > 3 { x += 1; } } if x * 900_000_000_000_000_000 > n { }").unwrap();
    assert!(!program.moving && program.proofs.is_empty() && program.invariants.is_empty());

    // m 在整个程序里什么数都可能（赋过 n）；可在这个 if 里面，它在 1 到 99 之间，而且没有再赋值。
    // let：语句 1、模式 1、数字 1。第一个 if：语句 1、if 1、比较 3、那一支里的赋值 2。第二个：语句 1、if 1、&& 1、两个比较 6。
    // for 是块里的一句：语句 1、两头 2；最多 99 圈，每圈 10 步。
    let guard = format!("let mut m = 10; if n > 3 {{ m = n; }} if m > 0 && m < 100 {{ for i in 0..m {{ if i > 5 {{ {HIT} }} }} }}");
    let (measured, program) = run(&guard).unwrap_or_else(|d| panic!("{}", d.msg));
    assert_eq!(measured.steps - plain, 3 + 7 + 9 + 3 + 99 * 10);
    // 理由只有一条，挂在循环的结尾 `m` 上：它不超过 99（用 m < 100）。从 0 数起，结尾有多小不用管。到那里记下的关系依次是
    // m <= 10、10 <= m（let；后来 m = n 把它们作废了，位置还留着）、m > 0、m < 100。
    assert!(program.moving && program.invariants.is_empty());
    assert_eq!(program.proofs.iter().map(|p| (p.what, p.mu, p.terms.clone())).collect::<Vec<_>>(), [(What::Upper, 1, vec![(3, 1)])]);
    // 比过以后又赋了值：比过的不算数了。
    assert!(run(&guard.replace("{ for", "{ m += 1; for")).unwrap_err().msg.contains("不知道它到多大的数为止"));
    // 在另一支里赋的值，也算赋过（不分先后，只看写在前面还是后面）。
    assert!(run(&guard.replace("{ for", "{ if n > 7 { m = 3; } for")).unwrap_err().msg.contains("不知道它到多大的数为止"));
    // 用作废了的那一条当理由：不认。
    let mut stale = program.clone();
    stale.proofs[0].terms[0].0 = 0;
    assert!(measure(&stale).unwrap_err().msg.contains("理由用不上"));
    // 不算可变变量的话，m 连式子都不算，理由没处挂。
    let mut still = program.clone();
    still.moving = false;
    assert!(measure(&still).unwrap_err().msg.contains("它说的不是一个用加、减、乘一个数字拼起来的式子"));
    // 算上可变变量，却一条理由也不带：这样的程序只有不算的那一种写法。
    let mut bare = program.clone();
    bare.proofs.clear();
    assert!(measure(&bare).unwrap_err().msg.contains("理由不成样子"));

    // 刚赋的值是几，也是一条关系：`x = 式子` 以后 x 等于那个式子，到下一次赋值为止。
    assert!(run("let mut x = 1; x = 7; x *= 2; if x > n { }").is_ok());
    // 乘完以后是几没有记下来（右边有它自己）：再乘一次就不知道了。
    assert!(run("let mut x = 1; x *= 2; x *= 2; if x > n { }").unwrap_err().msg.contains("超出 Int 范围"));
    assert!(run("let mut x = 1; for i in 0..3 { if i > 1 { x *= 2; } } if x > n { }").unwrap_err().msg.contains("超出 Int 范围"));
    // 循环里会被赋值的变量，进循环之前说过的都不算：转到第二圈它已经不是那个数了。
    let want = "let Some(want) = \"a,b\".split(\",\").collect(max: 8) else { return Finding::skipped(\"太多\"); }; let mut k = 0; if n == 0 { }";
    assert!(run(&format!("{want} for line in text.lines() {{ if k < want.len() {{ if line == want[k] {{ k += 1; }} }} }}")).is_ok());
    assert!(run(&format!("{want} if k < want.len() {{ for line in text.lines() {{ if line == want[k] {{ k += 1; }} }} }}")).unwrap_err().msg.contains("下标可能超出"));
    assert!(run(&format!("{want} for line in text.lines() {{ if k < want.len() {{ k += 1; if line == want[k] {{ }} }} }}")).unwrap_err().msg.contains("下标可能超出"));
    // 循环里不赋值的，照旧算数。
    assert!(run(&format!("{want} if k < want.len() {{ for line in text.lines() {{ if line == want[k] {{ {HIT} }} }} }}")).is_ok());
    // 比完以后、还在同一个条件里就赋了值：比过的不算数。
    assert!(run(&format!("{want} if k < want.len() && {{ k = 7; true }} {{ if \"a\" == want[k] {{ }} }}")).unwrap_err().msg.contains("下标可能超出"));
}

/// 循环里会变的计数器，和别的数之间的关系要带进循环里去，靠不变式：进循环时成立，转一圈以后还成立。
/// 不变式也是找出来的，跟着程序走；核对的时候只做这两件事。
#[test]
fn an_invariant_carries_a_relation_through_a_loop() {
    use wye_core::ir::{Invariant, What};
    use wye_core::rules::HELD;
    let run = |body: &str| proved("", READS, &format!("{READ} {NUM} {body} {PASS}"));
    let plain = run("if n == 0 { }").unwrap().0.steps - 5;
    const SMALL: &str = "if n < 0 || n > 100 { return Finding::skipped(\"不合适\"); }";
    // count 最多加 n 次，所以不比 n 大，n - count + 1 不会是 0。光看范围，两个数都在 0 到 100 之间，差可以是 -100。
    // if 13 步（和 LOW 一样）；let 3 步；for 的头 3 步，最多 100 圈，每圈 10 步（一圈 1、模式 1、if 1、比较 3、赋值 4）；
    // 最后的 if：语句 1、if 1、比较 1、除法 1、100、加、减、n、count、1、5 一共 7，离开的那一支 4。
    let body = format!("{SMALL} let mut count = 0; for i in 0..n {{ if i > 3 {{ count += 1; }} }} if 100 / (n - count + 1) > 5 {{ {HIT} }}");
    let (measured, program) = run(&body).unwrap_or_else(|d| panic!("{}", d.msg));
    assert_eq!(measured.steps - plain, 13 + 3 + 3 + 100 * 10 + 15);
    // 变量依次是 text、n、count、i。进循环时记下的关系：n >= 0、n <= 100、count <= 0、0 <= count。
    // 不变式是 count - i <= 0，进循环时（i 是 0）就是第 2 条关系；转一圈 i 加 1、count 最多加 1，守得住。
    // 出了循环，i 换成 n：count <= n。除数不小于 1 的理由用的就是它。
    assert!(program.moving);
    let [invariant] = program.invariants.as_slice() else { panic!("{:?}", program.invariants) };
    assert_eq!((invariant.terms.clone(), invariant.constant, invariant.mu, invariant.by.clone()), (vec![(2, 1), (3, -1)], 0, 1, vec![(2, 1)]));
    assert_eq!(program.proofs.iter().map(|p| (p.what, p.mu, p.terms.clone())).collect::<Vec<_>>(), [(What::Lower, 1, vec![(HELD, 1)])]);

    let with = |edit: &dyn Fn(&mut wye_core::ir::Program)| {
        let mut changed = program.clone();
        edit(&mut changed);
        measure(&changed).map(|m| m.steps).map_err(|d| d.msg)
    };
    assert_eq!(with(&|_| {}), Ok(measured.steps));
    // 说得松一点（count <= i + 1、count <= 2 * i）：两件事都还成立，可出了循环得到的不够用了。
    assert!(with(&|p| p.invariants[0].constant = -1).unwrap_err().contains("除数可能是 0"));
    assert!(with(&|p| p.invariants[0].terms[1].1 = -2).unwrap_err().contains("除数可能是 0"));
    // 说得紧一点（count + 1 <= i）：进循环时就不成立。乘数不对、不给理由，也一样。
    for edit in [(&|p: &mut wye_core::ir::Program| p.invariants[0].constant = 1) as &dyn Fn(&mut wye_core::ir::Program), &|p| p.invariants[0].terms[0].1 = 2, &|p| p.invariants[0].by.clear(), &|p| p.invariants[0].mu = 2] {
        assert_eq!(with(edit).unwrap_err(), "程序带着的一条不变式用不上：进循环的时候不一定成立");
    }
    // count <= 0：进循环时成立，转一圈就守不住了。
    assert_eq!(with(&|p| _ = p.invariants[0].terms.pop()).unwrap_err(), "程序带着的一条不变式用不上：转一圈以后不一定还成立");
    // i 每圈只加 1：2 * count <= i 进得去（进循环时 count 是 0，那条关系用两遍），守不住。
    assert_eq!(with(&|p| (p.invariants[0].terms[0].1, p.invariants[0].by[0].1) = (2, 2)).unwrap_err(), "程序带着的一条不变式用不上：转一圈以后不一定还成立");
    // 写得不成样子的理由：乘数是 0、用到一条没有的关系、用到一条不变式（它自己还没起作用）。
    for edit in [(&|p: &mut wye_core::ir::Program| p.invariants[0].mu = 0) as &dyn Fn(&mut wye_core::ir::Program), &|p| p.invariants[0].by[0].0 = 9, &|p| p.invariants[0].by[0].0 = HELD] {
        assert!(with(edit).unwrap_err().starts_with("程序带着的一条不变式用不上："));
    }
    // 挂错了地方（不是循环）：理由找不到它。
    assert!(with(&|p| p.invariants[0].node += 1).unwrap_err().contains("理由用不上"));
    // 多带一条没人用的（i >= 0，成立，也守得住）。
    let idle = Invariant { terms: vec![(3, -1)], by: Vec::new(), ..invariant.clone() };
    assert_eq!(with(&|p| p.invariants.push(idle.clone())).unwrap_err(), "程序带着一条用不上的不变式");
    // 变量 0 是读进来的文字。不可变的文字变量在式子里代表它有多少字节（S22）：这一条写得成样子，只是不成立。
    assert_eq!(with(&|p| p.invariants[0].terms[0].0 = 0).unwrap_err(), "程序带着的一条不变式用不上：进循环的时候不一定成立");
    // 表不成样子：重复、没排好、提到不是整数的变量（可变的文字变量不算数）、系数是 0、不算可变变量却带着不变式。
    for edit in [
        (&|p: &mut wye_core::ir::Program| p.invariants.push(p.invariants[0].clone())) as &dyn Fn(&mut wye_core::ir::Program),
        &|p| p.invariants.insert(0, idle.clone()),
        &|p| p.invariants[0].terms.swap(0, 1),
        &|p| (p.locals[0].mutable, p.invariants[0].terms[0].0) = (true, 0),
        &|p| p.invariants[0].terms[0].1 = 0,
        &|p| p.invariants[0].terms.clear(),
        &|p| p.invariants[0].node = u32::MAX,
        &|p| p.moving = false,
    ] {
        assert!(with(edit).unwrap_err().contains("理由不成样子"));
    }

    // 一圈加 2：count <= 2 * i，出了循环是 count <= 2 * n。
    assert!(run(&format!("{SMALL} let mut count = 0; for i in 0..n {{ if i > 3 {{ count += 2; }} }} if 100 / (2 * n - count + 1) > 5 {{ {HIT} }}")).is_ok());
    assert!(run(&format!("{SMALL} let mut count = 0; for i in 0..n {{ if i > 3 {{ count += 2; }} }} if 100 / (n - count + 1) > 5 {{ {HIT} }}")).unwrap_err().msg.contains("除数可能是 0"));
    // 在循环里面用，要在加之前：加了以后，说过的就不算数了，要等转到下一圈。
    assert!(run(&format!("{SMALL} let mut count = 0; for i in 0..n {{ if 100 / (i - count + 1) > 5 {{ count += 1; }} }}")).is_ok());
    assert!(run(&format!("{SMALL} let mut count = 0; for i in 0..n {{ count += 1; if 100 / (i - count + 2) > 5 {{ {HIT} }} }}")).unwrap_err().msg.contains("除数可能是 0"));
    // 提前 break 出来的也算：那一圈里加没加都不比 n 大。
    assert!(run(&format!("{SMALL} let mut count = 0; for i in 0..n {{ if i > 3 {{ count += 1; }} if i > 50 {{ break; }} }} if 100 / (n - count + 1) > 5 {{ {HIT} }}")).is_ok());
    // 循环套循环：里面那一层一圈最多加 1，外面一圈就是最多加 3。
    assert!(run(&format!("{SMALL} let mut count = 0; for i in 0..n {{ for j in 0..3 {{ if j > i {{ count += 1; }} }} }} if 100 / (3 * n - count + 1) > 5 {{ {HIT} }}")).is_ok());
    // 直接赋了别的值（见下一条测试）：找得到的不变式是 count <= i + 1，出了循环不够用。
    assert!(run(&format!("{SMALL} let mut count = 0; for i in 0..n {{ if i > 3 {{ count = i + 1; }} }} if 100 / (n - count + 1) > 5 {{ {HIT} }}")).unwrap_err().msg.contains("除数可能是 0"));
    // 走一串值的循环没有循环变量：带得进去的只有“转一圈不会变大”的（count >= 0 这样的）。
    assert!(run(&format!("{SMALL} let mut count = n; for line in text.lines() {{ if line.is_empty() {{ count += 1; }} }} if 100 / (count - n + 1) > 5 {{ {HIT} }}")).is_ok());
}

/// 不变式还有一种守法：循环体里给它的变量赋值的那一句，带着一条理由说“过了这一句它还成立”——
/// 把不变式里那个变量换成新的值，照理由从赋值以前知道的关系里加出来。加之前比过的计数器、直接赋成循环变量的下标，靠的是这个。
#[test]
fn an_invariant_can_survive_an_assignment() {
    use wye_core::ir::{Invariant, Program, Proof, What};
    use wye_core::rules::HELD;
    let run = |body: &str| proved("", READS, &format!("{READ} {NUM} {body} {PASS}"));
    let shape = |p: &Program| p.proofs.iter().map(|q| (q.what, q.mu, q.terms.clone())).collect::<Vec<_>>();
    // 数空行，数到 3 为止。seen 在整个程序里的范围是 0 到“有多少行”；靠不变式 seen <= 3，除数 4 - seen 才不会是 0。
    const COUNT: &str = "let mut seen = 0; for line in text.lines() { if seen < 3 && line.is_empty() { seen += 1; } }";
    let (measured, program) = run(&format!("{COUNT} if 100 / (4 - seen) > n {{ }}")).unwrap_or_else(|d| panic!("{}", d.msg));
    // 和不用除法的比：`if seen > n { }` 是 5 步；这里是语句 1、if 1、比较 1、除法 1、100、减法、4、seen、n，一共 9 步。
    assert_eq!(measured.steps - run(&format!("{COUNT} if seen > n {{ }}")).unwrap().0.steps, 4);
    // 变量依次是 text、n、seen、line。关系：seen <= 0、0 <= seen（let；进循环就作废了），条件成立的那一支里 seen <= 2。
    // 不变式 seen - 3 <= 0 挂在循环上，进循环时凭第 0 条；`seen + 1` 上的理由说它过了这一句还成立，凭的是第 2 条；
    // 出了循环它还在，除数不小于 1 凭的是它。
    let [held] = program.invariants.as_slice() else { panic!("{:?}", program.invariants) };
    assert_eq!((held.terms.clone(), held.constant, held.mu, held.by.clone()), (vec![(2, 1)], -3, 1, vec![(0, 1)]));
    assert_eq!(shape(&program), [(What::Kept(0), 1, vec![(2, 1)]), (What::Lower, 1, vec![(HELD, 1)])]);

    let with = |p: &Program, edit: &dyn Fn(&mut Program)| {
        let mut changed = p.clone();
        edit(&mut changed);
        measure(&changed).map(|m| m.steps).map_err(|d| d.msg)
    };
    assert_eq!(with(&program, &|_| {}), Ok(measured.steps));
    // 没有那条理由，这一句就照“转一圈最多加 1”算：守不住。
    assert_eq!(with(&program, &|p| _ = p.proofs.remove(0)).unwrap_err(), "程序带着的一条不变式用不上：转一圈以后不一定还成立");
    // 理由不对：不凭任何关系；凭一条作废了的；说的是表里没有的不变式。
    assert_eq!(with(&program, &|p| p.proofs[0].terms.clear()).unwrap_err(), "程序带着的一条不变式用不上：过了一句赋值不一定还成立");
    assert!(with(&program, &|p| p.proofs[0].terms[0].0 = 0).unwrap_err().starts_with("程序带着的一条不变式用不上："));
    assert!(with(&program, &|p| p.proofs[0].what = What::Kept(1)).unwrap_err().contains("理由不成样子"));
    // 挂到别的表达式上：那里不是赋值，没有人查它；这一句又照“最多加 1”算了。
    assert!(with(&program, &|p| p.proofs[0].node -= 1).is_err());
    // 说得松一些（seen <= 4）：进得去、过得了赋值，出了循环不够用。说得紧一些（seen <= 2）：过不了赋值。
    assert!(with(&program, &|p| p.invariants[0].constant = -4).unwrap_err().contains("除数可能是 0"));
    assert_eq!(with(&program, &|p| p.invariants[0].constant = -2).unwrap_err(), "程序带着的一条不变式用不上：过了一句赋值不一定还成立");

    // 比得松了、加得多了：找得到的不变式是 seen <= 4，不够用。
    assert!(run(&format!("{} if 100 / (4 - seen) > n {{ }}", COUNT.replace("seen < 3", "seen <= 3"))).unwrap_err().msg.contains("除数可能是 0"));
    assert!(run(&format!("{} if 100 / (4 - seen) > n {{ }}", COUNT.replace("seen += 1", "seen += 2"))).unwrap_err().msg.contains("除数可能是 0"));
    // 先比、不够就离开，再加：一样。
    assert!(run("let mut seen = 0; for line in text.lines() { if seen >= 3 { break; } if line.is_empty() { seen += 1; } } if 100 / (4 - seen) > n { }").is_ok());
    // 一圈里加两次，各比各的：前一处把不变式作废了，后一处不靠它，靠的是自己的条件。有一处没比就不行。
    const TWICE: &str = "let mut seen = 0; for line in text.lines() { if seen < 3 && line.is_empty() { seen += 1; } if seen < 3 && line == \"x\" { seen += 1; } } if 100 / (4 - seen) > n { }";
    let (_, twice) = run(TWICE).unwrap_or_else(|d| panic!("{}", d.msg));
    // 两处凭的都是“第 2 条”：前一个 if 里记下的出了 if 就没有了，后一个 if 的条件又记在同一个位置上。
    assert_eq!(shape(&twice), [(What::Kept(0), 1, vec![(2, 1)]), (What::Kept(0), 1, vec![(2, 1)]), (What::Lower, 1, vec![(HELD, 1)])]);
    assert!(run(&TWICE.replace("seen < 3 && line == \"x\"", "line == \"x\"")).unwrap_err().msg.contains("除数可能是 0"));
    // 和别的变量比：数到 n 为止，出了循环不比 n 大。
    const SMALL: &str = "if n < 0 || n > 100 { return Finding::skipped(\"不合适\"); }";
    assert!(run(&format!("{SMALL} let mut seen = 0; for line in text.lines() {{ if seen < n && line.is_empty() {{ seen += 1; }} }} if 100 / (n - seen + 1) > 5 {{ }}")).is_ok());
    // 直接赋成循环变量：不比它大。i - last + 1 不会是 0。赋成 i + 1 就说不成了。
    assert!(run(&format!("{SMALL} let mut last = 0; for i in 0..n {{ if 100 / (i - last + 1) > 5 {{ last = i; }} }}")).is_ok());
    assert!(run(&format!("{SMALL} let mut last = 0; for i in 0..n {{ if 100 / (i - last + 1) > 5 {{ last = i + 1; }} }}")).unwrap_err().msg.contains("除数可能是 0"));

    // 前面先减一次。减的那一句也带上了理由：seen - 1 <= 3 凭的是不变式自己（它到那一句还算数）。
    // 加的那一句凭的还是条件（光凭不变式自己说不成：加了 1）。
    let (measured, program) = run("let mut seen = 0; for line in text.lines() { if line == \"x\" { seen -= 1; } if seen < 3 && line.is_empty() { seen += 1; } } if 100 / (4 - seen) > n { }").unwrap_or_else(|d| panic!("{}", d.msg));
    assert_eq!(shape(&program), [(What::Kept(0), 1, vec![(HELD, 1)]), (What::Kept(0), 1, vec![(2, 1)]), (What::Lower, 1, vec![(HELD, 1)])]);
    // 再带一条 2 × seen <= 6：进循环凭第 0 条（乘 2），减的那一句凭它自己，加的那一句凭条件（乘 2）。
    // 每一件都核对得过，可没有别的理由用到它：“自己过了赋值还成立”不算用到。
    let (down, up) = (program.proofs[0].node, program.proofs[1].node);
    let more = |p: &mut Program| {
        p.invariants.push(Invariant { terms: vec![(2, 2)], constant: -6, mu: 1, by: vec![(0, 2)], ..p.invariants[0].clone() });
        p.proofs.insert(1, Proof { node: down, what: What::Kept(1), mu: 1, terms: vec![(HELD | 1, 1)] });
        p.proofs.insert(3, Proof { node: up, what: What::Kept(1), mu: 1, terms: vec![(2, 2)] });
    };
    assert_eq!(with(&program, &more).unwrap_err(), "程序带着一条用不上的不变式");
    // 除数那里两条都用上（3 × (seen - 4) 减去两条，剩 -3）：放行，一步不差。只用新的那一条，原来那条就成了多余的。
    let both = |p: &mut Program| {
        more(p);
        (p.proofs[4].mu, p.proofs[4].terms) = (3, vec![(HELD, 1), (HELD | 1, 1)]);
    };
    assert_eq!(with(&program, &both), Ok(measured.steps));
    let other = |p: &mut Program| {
        more(p);
        (p.proofs[4].mu, p.proofs[4].terms) = (2, vec![(HELD | 1, 1)]);
    };
    assert_eq!(with(&program, &other).unwrap_err(), "程序带着一条用不上的不变式");
}

/// 不变式过分岔：`if`、`match`、`let … else`、`&&` / `||` 的右边，每一支（走得到头的）末尾它都算数，出来才算数。
/// 里面一层循环里动过它，出来就不算数。
#[test]
fn an_invariant_crosses_a_branch_when_every_arm_keeps_it() {
    use wye_core::ir::{Program, What};
    use wye_core::rules::HELD;
    let run = |body: &str| proved("", READS, &format!("{READ} {NUM} let mut seen = 0; for line in text.lines() {{ if line.is_empty() {{ }} {body} if 100 / (4 - seen) > n {{ }} }} {PASS}"));
    let ok = |body: &str| _ = run(body).unwrap_or_else(|d| panic!("{body}\n{}", d.msg));
    let no = |body: &str| assert!(run(body).err().unwrap_or_else(|| panic!("{body}")).msg.contains("除数可能是 0"), "{body}");
    // 加之前比过，加完在循环里面接着用。没比的那一支把它弄坏了，就不行。
    ok("if seen < 3 { seen += 1; }");
    ok("if line == \"x\" { if seen < 3 { seen += 1; } } else { seen = 0; }");
    ok("if line == \"x\" { seen = 3; } else if line == \"y\" { if seen < 3 { seen += 1; } } else if line == \"z\" { seen -= 1; }");
    no("if line == \"x\" { if seen < 3 { seen += 1; } } else { seen += 1; }");
    no("if line == \"x\" { if seen < 3 { seen += 1; } } else { seen = 4; }");
    // match 的各支也一样。
    ok("match line.split_once(\"=\") { Some((key, _)) => { if key == \"x\" && seen < 3 { seen += 1; } } None => { seen = 0; } }");
    no("match line.split_once(\"=\") { Some((key, _)) => { if key == \"x\" && seen < 3 { seen += 1; } } None => { seen = 4; } }");
    // 加完就去下一圈、就离开的那一支，后面的代码看不到它。
    ok("if line == \"x\" { if seen < 3 { seen += 1; } continue; }");
    ok("let Some(_) = line.parse_int() else { if seen < 3 { seen += 1; } continue; };");
    ok("if line == \"x\" { seen = 0; break; }");
    // 里面一层循环里加的：外面那条不变式出了里面的循环不算数；里面的循环自己带一条，出来接着用。
    ok("for word in line.split(\" \") { if seen < 3 && word == \"x\" { seen += 1; } }");
    // `&&` 的右边走了或者没走：两样都算数。
    ok("if line == \"x\" && { if seen < 3 { seen += 1; } true } { }");
    ok("if seen < 3 { seen += 1; } if line == \"x\" || { seen -= 1; true } { }");
    no("if line == \"x\" && { seen += 1; true } { }");
    // 条件里的赋值是一定走的。
    ok("if seen < 3 { seen += 1; } if { seen -= 1; line == \"x\" } { }");
    // match 的条件里有赋值的，不对各支：动过的一律不算数（这里其实是算数的，说不出来）。
    no("if seen < 3 { seen += 1; } match line.parse_int() { Some(v) if { seen -= 1; v > 2 } => {} _ => {} }");
    ok("if seen < 3 { seen += 1; } match line.parse_int() { Some(v) if v > 2 => { seen -= 1; } _ => {} }");

    // 两支各带一条理由：加的那一支凭条件，减的那一支凭不变式自己（走 else 的时候它还算数：两支都从分岔时的样子出发）。
    let (measured, program) = run("if line == \"x\" { if seen < 3 { seen += 1; } } else { seen -= 1; }").unwrap_or_else(|d| panic!("{}", d.msg));
    let shape = |p: &Program| p.proofs.iter().map(|q| (q.what, q.mu, q.terms.clone())).collect::<Vec<_>>();
    assert_eq!(shape(&program), [(What::Kept(0), 1, vec![(2, 1)]), (What::Kept(0), 1, vec![(HELD, 1)]), (What::Lower, 1, vec![(HELD, 1)])]);
    let with = |edit: &dyn Fn(&mut Program)| {
        let mut changed = program.clone();
        edit(&mut changed);
        measure(&changed).map(|m| m.steps).map_err(|d| d.msg)
    };
    assert_eq!(with(&|_| {}), Ok(measured.steps));
    // 拿掉减的那一支的理由：转一圈还是守得住（只减不加），可那一支末尾它不算数了，出了 if 也就不算数。
    assert_eq!(with(&|p| _ = p.proofs.remove(1)).unwrap_err(), "这里挂着的一条理由用不上：它用到的那条关系，走到这里还不知道");
    // 拿掉加的那一支的理由：转一圈就守不住了；在那之前，出了 if 它已经不算数。
    assert_eq!(with(&|p| _ = p.proofs.remove(0)).unwrap_err(), "这里挂着的一条理由用不上：它用到的那条关系，走到这里还不知道");
}

/// 除数是不是 0 也一样：范围里有 0、关系说明得了它不是 0 的，过。
#[test]
fn a_relation_can_show_a_divisor_is_not_zero() {
    let small = "if lo < 0 || lo > 10 || hi < 0 || hi > 10 { return Finding::skipped(\"不合适\"); }";
    let divide = format!("if 100 / (hi - lo) > 50 {{ {HIT} }}");
    // 光看范围，hi - lo 在 -10 到 10 之间，里面有 0。
    assert!(refused(READS, &format!("{READ} {TWO} {small} {divide} {PASS}")).contains("除数可能是 0"));
    // hi 比 lo 大：差至少是 1。理由一条，说的是那个减法的下界。
    let (_, program) = proved("", READS, &format!("{READ} {TWO} {small} if hi <= lo {{ {LEAVE} }} {divide} {PASS}")).unwrap_or_else(|d| panic!("{}", d.msg));
    assert_eq!(program.proofs.iter().map(|p| p.what).collect::<Vec<_>>(), [wye_core::ir::What::Lower]);
    // 只知道不比 lo 小：差可能是 0。
    assert!(refused(READS, &format!("{READ} {TWO} {small} if hi < lo {{ {LEAVE} }} {divide} {PASS}")).contains("除数可能是 0"));
}

/// 一行最多 4 段，收成数组。let：语句 1 + 模式 2 + collect 1 + split 1 + 两段文字 2 + 数字 1 = 8 步；
/// 切一遍 63 + 5 + 1 粒；收的时候从头再切一遍 63 + 5 粒；收进来的每个成员 1 步（5 个字节最多 6 段，数组最多 4 个：4 步）；else 里 4 步。
const PARTS: &str = "let Some(parts) = \"a:b:c\".split(\":\").collect(max: 4) else { return Finding::skipped(\"太多\"); };";
const PARTS_GRAINS: u64 = (8 + 4 + 4) * 64 + 69 + 68;

#[test]
fn an_array_costs_its_members_and_an_index_is_one_more_node() {
    // 直接写出来的数组：语句 1 + 模式 1 + 数组 1 + 三个数 3。
    // if：语句 1 + if 1 + 比较 1 + 下标 1 + 里面的数 1 + len 1 + 变量 1。被取下标的那个数组不是一个表达式，不另算。
    assert_eq!(steps("", &format!("let a = [1, 2, 3]; if a[2] > a.len() {{ }} {PASS}")), 6 + 7 + 1);
    // 收来的数组（见 PARTS）。外面的 if：语句 1 + if 1 + 比较 1 + len 1 + 变量 1 + 数 1；里面的 if 是块的值：if 1 + is_empty 1 + 下标 1 + 数 1 + 离开 4；结论 1。
    assert_eq!(steps("", &format!("{PARTS} if parts.len() > 2 {{ if parts[2].is_empty() {{ {HIT} }} }} {PASS}")), from_grains(PARTS_GRAINS + (6 + 8 + 1) * 64));
    // `max:` 多一个，多一步；这串值本来就没有那么多的时候，按它最多有几个算（"a:b:c" 5 个字节，最多 6 段）。
    let collect = |max: u32| steps("", &format!("let Some(parts) = \"a:b:c\".split(\":\").collect(max: {max}) else {{ return Finding::skipped(\"太多\"); }}; if parts.len() > 2 {{ }} {PASS}"));
    assert_eq!(collect(5) - collect(4), 1);
    assert_eq!(collect(6) - collect(5), 1);
    assert_eq!(collect(7), collect(6));
    assert_eq!(collect(256), collect(6));
    // 一个一个走：圈数是数组最多有几个；不用再切，不另收扫文字的钱。for：语句 1 + 变量 1；每圈：圈 1 + 模式 1 + if 1 + 调用 1 + 变量 1 + 离开 4。
    assert_eq!(steps("", &format!("{PARTS} for p in parts {{ if p.is_empty() {{ {HIT} }} }} {PASS}")), from_grains(PARTS_GRAINS + (2 + 4 * 9 + 1) * 64));
    // 成员是从那段文字里切出来的，每个最长就是那段文字的长度。走数组不摊：每圈都按最长的收，比一次 63 + 5 + 1 粒。
    assert_eq!(steps("", &format!("{PARTS} for p in parts {{ if p == \"x\" {{ {HIT} }} }} {PASS}")), from_grains(PARTS_GRAINS + (2 + 4 * 10 + 1) * 64 + 4 * 69));
    // 直接写出来的数组拿来走：for 语句 1 + 数组 1 + 两段文字 2；两圈。
    assert_eq!(steps("", &format!("for p in [\"/a\", \"/b\"] {{ if p.is_empty() {{ {HIT} }} }} {PASS}")), 4 + 2 * 9 + 1);
    // 成员是元组：let 语句 1 + 模式 1 + 数组 1 + 两个元组各 3；取出来拆开：语句 1 + 模式 3 + 下标 1 + 数 1；if：语句 1 + if 1 + && 1 + 调用 2 + 比较 3。
    assert_eq!(steps("", &format!("let a = [(\"a\", 1), (\"b\", 2)]; let (x, y) = a[1]; if x.is_empty() && y > 0 {{ }} {PASS}")), 9 + 6 + 8 + 1);
}

/// 下标不会越界：要么看范围就知道，要么带一条理由（下标 − 长度 + 1 <= 0），理由挂在取下标的那个式子上。
#[test]
fn an_index_is_shown_to_be_inside_the_array() {
    use wye_core::ir::What;
    let whats = |body: &str| proved("", "", &format!("{body} {PASS}")).unwrap_or_else(|d| panic!("{body}\n{}", d.msg)).1.proofs.iter().map(|p| p.what).collect::<Vec<_>>();
    let no = |body: &str| refused("", &format!("{body} {PASS}"));
    let take = format!("if parts[2].is_empty() {{ {HIT} }}");
    // 直接写出来的数组，长度是知道的：看范围就够，不带理由。
    assert!(whats("let a = [1, 2, 3]; if a[2] > 0 { }").is_empty());
    assert_eq!(no("let a = [1, 2, 3]; if a[3] > 0 { }"), "下标超出了数组 `a` 的长度：它只有 3 个成员，下标最大到 2");
    assert_eq!(no("let a = [1, 2, 3]; if a[-1] > 0 { }"), "下标可能是负数");
    // 收来的数组只知道最多几个：先看够不够长。条件把数组的长度收窄了，还是看范围，不带理由。
    assert_eq!(no(&format!("{PARTS} {take}")), "下标可能超出数组 `parts` 的长度：它可能一个成员都没有");
    assert!(whats(&format!("{PARTS} if parts.len() > 2 {{ {take} }}")).is_empty());
    assert!(whats(&format!("{PARTS} if parts.len() < 3 {{ {LEAVE} }} {take}")).is_empty());
    assert!(whats(&format!("{PARTS} if parts.len() != 3 {{ {LEAVE} }} {take}")).is_empty());
    assert!(whats(&format!("{PARTS} if parts.len() == 3 {{ {take} }}")).is_empty());
    assert!(whats(&format!("{PARTS} if 2 < parts.len() {{ {take} }}")).is_empty());
    assert_eq!(no(&format!("{PARTS} if parts.len() < 2 {{ {LEAVE} }} {take}")), "下标可能超出数组 `parts` 的长度：只知道它至少有 2 个成员");
    assert_eq!(no(&format!("{PARTS} if parts[4].is_empty() {{ {HIT} }}")), "下标超出了数组 `parts` 的长度：它最多 4 个成员，下标最大到 3");
    // 条件里没有离开，出了 if 就不算数。
    assert!(no(&format!("{PARTS} if parts.len() > 2 {{ }} {take}")).contains("它可能一个成员都没有"));
    // 看的是另一个数组的长度：不算数。
    assert!(no(&format!("{PARTS} let other = [1, 2, 3]; if other.len() > 2 {{ {take} }}")).contains("它可能一个成员都没有"));

    // 下标是循环变量：光看范围不够（i 最大到 3，数组可能是空的），要靠“i 比长度小”。一条理由。
    let walk = format!("{PARTS} for i in 0..parts.len() {{ if parts[i].is_empty() {{ {HIT} }} }}");
    assert_eq!(whats(&walk), [What::Index]);
    // for：语句 1 + 数 1 + len 1 + 变量 1；每圈：圈 1 + 模式 1 + if 1 + 调用 1 + 下标 1 + 变量 1 + 离开 4；最多 4 圈；结论 1。
    assert_eq!(steps("", &format!("{walk} {PASS}")), from_grains(PARTS_GRAINS + (4 + 4 * 10 + 1) * 64));
    // 前一个和后一个比：i 从 1 开始，i - 1 不是负数（看范围），比长度小要理由；parts[i] 又一条。
    assert_eq!(whats(&format!("{PARTS} for i in 1..parts.len() {{ if parts[i - 1] == parts[i] {{ {HIT} }} }}")), [What::Index, What::Index]);
    // 走过了头、往后多看一个、往前多看一个：都拒。
    assert!(no(&format!("{PARTS} for i in 0..parts.len() + 1 {{ if parts[i].is_empty() {{ {HIT} }} }}")).contains("下标可能超出数组 `parts` 的长度"));
    assert!(no(&format!("{PARTS} for i in 0..parts.len() {{ if parts[i + 1].is_empty() {{ {HIT} }} }}")).contains("下标可能超出数组 `parts` 的长度"));
    assert_eq!(no(&format!("{PARTS} for i in 0..parts.len() {{ if parts[i - 1].is_empty() {{ {HIT} }} }}")), "下标可能是负数");
    // 自己比：if 里面知道 i 比长度小。
    // for：语句 1 + 两个数 2；每圈：圈 1 + 模式 1 + 外面的 if 5（if、比较、变量、len、变量）+ 里面的 if 8；10 圈。
    let guarded = format!("{PARTS} for i in 0..10 {{ if i < parts.len() {{ if parts[i].is_empty() {{ {HIT} }} }} }}");
    assert_eq!(whats(&guarded), [What::Index]);
    assert_eq!(steps("", &format!("{guarded} {PASS}")), from_grains(PARTS_GRAINS + (3 + 10 * 15 + 1) * 64));

    // 长度先放进变量：这个变量就是长度，判断它等于判断长度。
    let named = format!("{PARTS} let n = parts.len(); if n < 3 {{ {LEAVE} }} {take}");
    assert_eq!(whats(&named), [What::Index]);
    // let：语句 1 + 模式 1 + len 1 + 变量 1；if：语句 1 + if 1 + 比较 3 + 离开 4；if：语句 1 + if 1 + 调用 1 + 下标 1 + 数 1 + 离开 4；结论 1。
    assert_eq!(steps("", &format!("{named} {PASS}")), from_grains(PARTS_GRAINS + (4 + 9 + 9 + 1) * 64));
    // 最后一个：长度减一。减出来可能是 -1，先挡住。
    assert_eq!(whats(&format!("{PARTS} let last = parts.len() - 1; if last < 0 {{ {LEAVE} }} if parts[last].is_empty() {{ {HIT} }}")), [What::Index]);
    assert_eq!(no(&format!("{PARTS} let last = parts.len() - 1; if parts[last].is_empty() {{ {HIT} }}")), "下标可能是负数");
    // 从文字里来的数当下标：两头都要限住。
    let from_text = |guard: &str| format!("{PARTS} let Some(n) = \"2\".parse_int() else {{ {LEAVE} }}; {guard} if parts[n].is_empty() {{ {HIT} }}");
    assert_eq!(no(&from_text("")), "下标可能是负数");
    assert!(no(&from_text(&format!("if n < 0 {{ {LEAVE} }}"))).contains("下标可能超出数组 `parts` 的长度"));
    assert_eq!(whats(&from_text(&format!("if n < 0 || n >= parts.len() {{ {LEAVE} }}"))), [What::Index]);
    // 可变的计数器当下标：它的范围是算出来的。最多加两回（0 到 2）、数组有 3 个：看范围就够；最多加三回就不行了。
    let counted = |rounds: u32| format!("let a = [1, 2, 3]; let mut n = 0; for i in 0..{rounds} {{ if i > 5 {{ n += 1; }} }} if a[n] > 0 {{ }}");
    assert!(whats(&counted(2)).is_empty());
    assert_eq!(no(&counted(3)), "下标可能超出数组 `a` 的长度：它只有 3 个成员");
}

/// 数组占的内存：每个成员按类型算（Int、Bool 8 字节，Str 16 字节，Option 再加 8 字节，元组是各项加起来），乘上最多几个。
/// 放数组的每个变量算一份，程序里每一处算出数组的式子算一份（读变量不算）。和走哪条路、转几圈没有关系。
#[test]
fn arrays_count_toward_memory() {
    let bytes = |contract: &str, body: &str| worst(contract, &format!("{body} {PASS}")).unwrap_or_else(|d| panic!("{body}\n{}", d.msg)).bytes;
    // 变量 3 × 8，写出来的那个式子 3 × 8。
    assert_eq!(bytes("", "let a = [1, 2, 3]; if a[2] > a.len() { }"), 24 + 24);
    // 没有放进变量的也算。
    assert_eq!(bytes("", &format!("for p in [\"/a\", \"/b\"] {{ if p.is_empty() {{ {HIT} }} }}")), 2 * 16);
    // 收来的按 `max:` 算，不管实际收到几个：变量 4 × 16，collect 那个式子 4 × 16。
    assert_eq!(bytes("", &format!("{PARTS} if parts.len() > 2 {{ }}")), 64 + 64);
    // 成员是 (Str, Int)：一个 24 字节。
    assert_eq!(bytes("", "let a = [(\"a\", 1), (\"b\", 2)]; let (x, y) = a[1]; if x.is_empty() && y > 0 { }"), 48 + 48);
    // 成员是 Option<Int>：一个 16 字节。
    assert_eq!(bytes("", "let a = [Some(1), None, Some(3)]; match a[0] { Some(_) => {}, None => {} }"), 48 + 48);
    // 换个名字是又一个变量；if、else 的那个块、写出来的两个数组各是一处式子：三个变量 72，四处式子 96。
    assert_eq!(bytes("", "let a = [1, 2, 3]; let b = a; let c = if b.len() > 2 { b } else { [4, 5, 6] }; if a[0] + c[0] > 0 { }"), 72 + 96);
    // 在循环里收：同一个变量同一时刻只放着一个，不按圈数乘。和读进来的文件内容加在一起。
    let looped = format!("{READ} for line in text.lines() {{ let Some(parts) = line.split(\":\").collect(max: 3) else {{ continue; }}; if parts.len() > 1 {{ if parts[1].is_empty() {{ {HIT} }} }} }}");
    assert_eq!(bytes(READS, &looped), 1024 + 48 + 48);
    // 函数里的数组也算，调用几次都只算一份：变量 8 × 16，collect 那个式子 8 × 16。
    let third = "fn third(line: Str) -> Str { let Some(p) = line.split(\":\").collect(max: 8) else { return \"\"; }; if p.len() < 3 { return \"\"; } p[2] }";
    assert_eq!(with_fns(third, "", &format!("if third(\"a:b:c\") == third(\"x\") {{ }} {PASS}")).unwrap().bytes, 128 + 128);
}

#[test]
fn the_memory_budget_covers_arrays() {
    let check = |contract: &str, body: &str| check_source(&program(contract, body), None).map(|(_, card, bounds)| (wye_bounds::line(&card, &bounds), wye_bounds::card(&card, &bounds))).map_err(|d| (d.msg, d.hint.unwrap_or_default()));
    // 最坏 14 步、数组 48 字节（见上面两条）。
    let body = format!("let a = [1, 2, 3]; if a[2] > a.len() {{ }} {PASS}");
    let (line, card) = check("budget steps 14, bytes 48 total", &body).unwrap();
    assert_eq!(line, "什么都不碰；1 种结论；最坏 14 步（预算 14）；不读文件，数组 48 字节（预算 48 字节）；一定终止");
    assert!(card.ends_with("\n上限（已核对：最坏情况也不会超过）\n  步数：最坏 14 步，预算 14 步\n  内存：不读文件，数组最多占 48 字节，预算 48 字节\n  一定终止：循环都有上界；不会除以零，算术不会溢出，下标不会越界\n"), "{card}");
    // 不能不写，不能窄；报错里给出该写多少。
    assert_eq!(check("budget steps 14 total", &body).unwrap_err(), ("契约里没有写内存预算".to_string(), "这项检查的数组最多占 48 字节。在 budget 里加上：bytes 48".to_string()));
    assert_eq!(check("budget steps 14, bytes 47 total", &body).unwrap_err(), ("数组最多要占 48 字节，契约只给了 47 字节".to_string(), "把它改成 bytes 48；或者把数组的 max: 调小。数组是按“最多几个成员”算的，程序里每提到一次算一份".to_string()));
    // 又读文件又用数组：加起来。读 1K；parts 这个变量 8 × 16，collect 那个式子 8 × 16。
    let both = format!("{READ} let Some(parts) = text.split(\":\").collect(max: 8) else {{ return Finding::skipped(\"太多\"); }}; if parts.len() > 0 {{ }} {PASS}");
    assert_eq!(check("reads \"/etc/x\" budget steps 1000, bytes 1K total", &both).unwrap_err().0, "最多要占 1,280 字节（读进 1 KB 文件内容，数组 256 字节），契约只给了 1 KB");
    assert_eq!(check("reads \"/etc/x\" budget steps 1000 total", &both).unwrap_err().1, "这项检查最多占 1,280 字节：读进 1 KB 文件内容，数组 256 字节。在 budget 里加上：bytes 1_280");
    let (line, card) = check("reads \"/etc/x\" budget steps 1000, bytes 2K total", &both).unwrap();
    assert!(line.ends_with("读进 1 KB，数组 256 字节（预算 2 KB）；一定终止"), "{line}");
    assert!(card.contains("\n  内存：最多读进 1 KB 文件内容，数组最多占 256 字节，预算 2 KB\n"), "{card}");
    // 没用数组的程序，卡片上一个字不变。
    let (_, card) = check("budget steps 1 total", PASS).unwrap();
    assert!(card.ends_with("  内存：不读文件\n  一定终止：循环都有上界；不会除以零，算术不会溢出\n"), "{card}");
}

/// 探针用了数组也要写内存预算；没用数组的探针照旧不许写（权限那一层拦的）。
#[test]
fn a_probe_with_arrays_states_its_memory() {
    let probe = |budget: &str| format!("probe third(line: Str max 64) -> Str budget {budget} total {{ let Some(parts) = line.split(\":\").collect(max: 8) else {{ return \"\"; }}; if parts.len() < 3 {{ return \"\"; }} parts[2] }}");
    // parts 这个变量 8 × 16，collect 那个式子 8 × 16。
    let (_, _, bounds) = check_source(&probe("steps 1000, bytes 256"), None).unwrap_or_else(|d| panic!("{}", d.msg));
    assert_eq!((bounds.bytes(), bounds.arrays()), (256, 256));
    assert_eq!(check_source(&probe("steps 1000"), None).unwrap_err().msg, "契约里没有写内存预算");
    assert_eq!(check_source(&probe("steps 1000, bytes 255"), None).unwrap_err().msg, "数组最多要占 256 字节，契约只给了 255 字节");
    let plain = check_source("probe p(a: Str max 9) -> Bool budget steps 9, bytes 9 total { a.is_empty() }", None).unwrap_err();
    assert_eq!(plain.msg, "探针的契约里不能有这一项");
    assert!(plain.hint.unwrap().contains("用了数组的再写 bytes"));
}

/// 缓冲区（S24）。价钱：声明 3 步（语句、那个空数组、变量名）；`push` 一句 1 步加算那个值；改一个成员一句 1 步加算下标、算值；
/// 取一个成员、问长度和数组一样（取 1 步加算下标；问长度是调用 1 步、名字 1 步）。
///
/// 核对的时候缓冲区的名字代表它**现在的长度**：声明的时候是 0，每加一个多 1。三件事都要有理由——
/// 加的时候还没满（`Room`）、取的下标在已经放进去的里面（`Index`）、改的下标也在（`Place`）。
#[test]
fn a_buffer_is_pushed_read_and_changed_only_where_that_is_shown_to_fit() {
    use wye_core::ir::What;
    let probe = |fns: &str, body: &str| {
        let text = format!("{fns} probe t(line: Str max 64) -> Int {{ {body} }}");
        let mut core = wye_types::check_source(&text).unwrap_or_else(|d| panic!("{body}\n前两层就没过：{}", d.msg));
        wye_perms::check(&core).unwrap_or_else(|d| panic!("{body}\n权限没过：{}", d.msg));
        wye_bounds::prove(&mut core)?;
        Ok::<_, Diag>((measure(&core)?, core))
    };
    let ok = |body: &str| probe("", body).unwrap_or_else(|d| panic!("{body}\n{}", d.msg));
    let no = |body: &str| match probe("", body) {
        Ok((m, _)) => panic!("{body}\n应该被拒，却算出了 {} 步", m.steps),
        Err(d) => d.msg,
    };
    let whats = |program: &wye_core::ir::Program| {
        let count = |what: What| program.proofs.iter().filter(|p| p.what == what).count();
        (count(What::Room), count(What::Index), count(What::Place))
    };
    const XS: &str = "let mut xs: [Int; max 4] = [];";
    // 最多转 6 圈，没满才加：最后里面有 0 到 4 个。
    const FILL: &str = "for i in 0..6 { if xs.len() < 4 { xs.push(i); } }";
    const FULL: &str = "往缓冲区 `xs` 里加的时候，看不出它还没满：它最多放 4 个";
    const BEYOND: &str = "下标可能超出缓冲区 `xs` 现在的长度：取的只能是已经放进去的成员";

    // 一句挨一句：声明 3；push(line.len()) 是语句 1、调用 1、变量 1；push(7) 是 2；
    // xs[1] = xs[0] 是语句 1、下标 1、取成员 2；最后的 if：if 1、比较 1、取成员 2、问长度 2，贵的那一支是 else（块 1、数 1）。
    let (measured, program) = ok(&format!("{XS} xs.push(line.len()); xs.push(7); xs[1] = xs[0]; if xs[1] > xs.len() {{ 1 }} else {{ 2 }}"));
    assert_eq!(measured, Measured { steps: 3 + 3 + 2 + 4 + 6 + 2, bytes: 32 });
    // 两次加各一条理由，两次取各一条，改的那一次一条。长度是几是一路记下来的：声明时是 0，加一个多 1。
    assert_eq!(whats(&program), (2, 2, 1));
    // 用了缓冲区的程序总是把可变的变量算进关系里；不变式一条也不用。
    assert!(program.moving && program.invariants.is_empty());
    // 理由少一条、多一条、换了一种说法，都不认。
    let with = |edit: &dyn Fn(&mut wye_core::ir::Program)| {
        let mut changed = program.clone();
        edit(&mut changed);
        measure(&changed).map(|m| m.steps).map_err(|d| d.msg)
    };
    assert_eq!(with(&|_| {}), Ok(20));
    let at = |what: What| program.proofs.iter().position(|p| p.what == what).unwrap();
    assert_eq!(with(&|p| _ = p.proofs.remove(at(What::Room))).unwrap_err(), FULL);
    assert_eq!(with(&|p| _ = p.proofs.remove(at(What::Index))).unwrap_err(), BEYOND);
    assert_eq!(with(&|p| _ = p.proofs.remove(at(What::Place))).unwrap_err(), "要改的下标可能超出缓冲区 `xs` 现在的长度：改的只能是已经放进去的成员");
    assert!(with(&|p| p.proofs[at(What::Place)].what = What::Index).unwrap_err().contains("理由"));
    assert!(with(&|p| p.proofs[at(What::Room)].what = What::Upper).is_err());
    assert!(with(&|p| p.proofs[at(What::Room)].mu = 0).unwrap_err().contains("理由"));
    assert!(with(&|p| p.moving = false).unwrap_err().contains("理由不成样子"));

    // 在循环里加：for 语句 1、两头 2；每圈：圈 1、模式 1、if 1、比较 1、问长度 2、数 1、那一句 push 2，一共 9 步，6 圈。最后：加 1、两次问长度各 2。
    let (measured, program) = ok(&format!("{XS} {FILL} xs.len() + line.len()"));
    assert_eq!(measured, Measured { steps: 3 + 3 + 6 * 9 + 5, bytes: 32 });
    assert_eq!(whats(&program), (1, 0, 0));
    // 一个一个取：let 3；for 语句 1、数 1、问长度 2；最多 4 圈，每圈：圈 1、模式 1、if 1、比较 1、取成员 2、数 1、那一句累加 4。最后：加 1、变量 1、问长度 2。
    let (measured, program) = ok(&format!("{XS} {FILL} let mut n = 0; for i in 0..xs.len() {{ if xs[i] > 3 {{ n += 1; }} }} n + line.len()"));
    assert_eq!(measured.steps, 3 + 3 + 6 * 9 + 3 + 4 + 4 * 11 + 4);
    assert_eq!(whats(&program), (1, 1, 0));
    // 一个一个改：每圈是圈 1、模式 1、那一句 3（语句、下标、值）。
    let (measured, program) = ok(&format!("{XS} {FILL} for i in 0..xs.len() {{ xs[i] = 0; }} xs.len() + line.len()"));
    assert_eq!(measured.steps, 3 + 3 + 6 * 9 + 4 + 4 * 5 + 5);
    assert_eq!(whats(&program), (1, 0, 1));

    // 没有判断就加、判断得不够、判断一次加两个：都看不出还没满。
    assert_eq!(no(&format!("{XS} for i in 0..6 {{ xs.push(i); }} xs.len() + line.len()")), FULL);
    assert_eq!(no(&format!("{XS} for i in 0..6 {{ if xs.len() <= 4 {{ xs.push(i); }} }} xs.len() + line.len()")), FULL);
    assert_eq!(no(&format!("{XS} for i in 0..6 {{ if xs.len() < 4 {{ xs.push(i); xs.push(i); }} }} xs.len() + line.len()")), FULL);
    // 判断的时候留出两个的地方，就能加两个；三个不行。
    assert_eq!(whats(&ok(&format!("{XS} {FILL} if xs.len() < 3 {{ xs.push(1); xs.push(2); }} xs.len() + line.len()")).1).0, 3);
    assert_eq!(no(&format!("{XS} {FILL} if xs.len() < 3 {{ xs.push(1); xs.push(2); xs.push(3); }} xs.len() + line.len()")), FULL);
    // 满了就离开（`break`、`return`），后面的那一句也过。
    ok(&format!("{XS} for part in line.split(\",\") {{ if xs.len() >= 4 {{ break; }} xs.push(part.len()); }} xs.len()"));
    ok(&format!("{XS} for part in line.split(\",\") {{ if xs.len() >= 4 {{ return 0 - 1; }} xs.push(part.len()); }} xs.len()"));
    // 不判断也行的时候：循环最多转 4 圈、每圈加一个——带一条不变式「长度不超过 i」（变量依次是 line、xs、i）。转 5 圈就不行了。
    // for 语句 1、两头 2；每圈：圈 1、模式 1、那一句 push 2。
    let (measured, program) = ok(&format!("{XS} for i in 0..4 {{ xs.push(i); }} xs.len() + line.len()"));
    assert_eq!(measured.steps, 3 + 3 + 4 * 4 + 5);
    let [invariant] = program.invariants.as_slice() else { panic!("{:?}", program.invariants) };
    assert_eq!((invariant.terms.clone(), invariant.constant), (vec![(1, 1), (2, -1)], 0));
    assert_eq!(whats(&program), (1, 0, 0));
    assert_eq!(no(&format!("{XS} for i in 0..5 {{ xs.push(i); }} xs.len() + line.len()")), FULL);
    // 循环套循环：里面一圈加一个，外面一圈就是两个；两层各有一条不变式。
    assert_eq!(ok(&format!("{XS} for i in 0..2 {{ for j in 0..2 {{ xs.push(i + j); }} }} xs.len() + line.len()")).1.invariants.len(), 2);
    assert_eq!(no(&format!("{XS} for i in 0..2 {{ for j in 0..3 {{ xs.push(i + j); }} }} xs.len() + line.len()")), FULL);

    // 取：一句挨一句加的，加了几个是知道的。最后一个是「长度减一」。
    ok(&format!("{XS} xs.push(line.len()); if xs[0] > 0 {{ 1 }} else {{ 2 }}"));
    ok(&format!("{XS} xs.push(line.len()); if xs[xs.len() - 1] > 0 {{ 1 }} else {{ 2 }}"));
    assert_eq!(no(&format!("{XS} xs.push(line.len()); if xs[1] > 0 {{ 1 }} else {{ 2 }}")), BEYOND);
    assert_eq!(no(&format!("{XS} if xs[0] > line.len() {{ 1 }} else {{ 2 }}")), BEYOND);
    assert_eq!(no(&format!("{XS} xs.push(line.len()); if xs[0 - 1] > 0 {{ 1 }} else {{ 2 }}")), "下标可能是负数");
    // 比类型上写的最多几个还大：不用看现在有几个。
    assert_eq!(no(&format!("{XS} xs.push(line.len()); if xs[4] > 0 {{ 1 }} else {{ 2 }}")), "下标超出了缓冲区 `xs` 的长度：它最多 4 个成员，下标最大到 3");
    // 长度先放进变量：那个变量是当时的长度，后来又加了一个，它还是原来的数——拿它取的正好是新加的那个。
    ok(&format!("{XS} xs.push(line.len()); let n = xs.len(); xs.push(2); if xs[n] > 0 {{ 1 }} else {{ 2 }}"));
    assert_eq!(no(&format!("{XS} xs.push(line.len()); let n = xs.len(); if xs[n] > 0 {{ 1 }} else {{ 2 }}")), BEYOND);
    // 循环里加过以后，里面有几个就说不准了：先问再取。
    assert_eq!(no(&format!("{XS} {FILL} if xs[0] > line.len() {{ 1 }} else {{ 2 }}")), BEYOND);
    ok(&format!("{XS} {FILL} if xs.len() < 1 {{ return line.len(); }} if xs[0] > 0 {{ 1 }} else {{ 2 }}"));
    ok(&format!("{XS} {FILL} if xs.len() > 2 && xs[2] > line.len() {{ 1 }} else {{ 2 }}"));
    // 进循环之前就放进去的，出了循环还在：带一条不变式「长度至少是 1」，它过得了循环体里的那一句 push。
    let (_, program) = ok(&format!("{XS} xs.push(line.len()); for i in 0..3 {{ if xs.len() < 4 {{ xs.push(i); }} }} if xs[0] > 0 {{ 1 }} else {{ 2 }}"));
    assert_eq!(program.invariants.len(), 1);
    // 可是「每圈加一个，所以出来以后有 4 个」说不出来：不变式里循环变量的系数不能是正的。
    assert_eq!(no(&format!("{XS} for i in 0..4 {{ xs.push(i); }} if xs[0] > line.len() {{ 1 }} else {{ 2 }}")), BEYOND);
    // 一边走一边加：走的是「进循环时的长度」那么多圈，可拿循环变量去取，要的是它比**现在的**长度小——加过以后说过的不算数了。
    assert_eq!(no(&format!("{XS} xs.push(line.len()); for i in 0..xs.len() {{ if xs.len() < 4 {{ xs.push(xs[i]); }} }} xs.len()")), BEYOND);

    // 分岔：每一支各算各的，合起来取说得最少的那一种。两支各加一个——出来以后正好一个。
    assert_eq!(whats(&ok(&format!("{XS} if line.is_empty() {{ xs.push(1); }} else {{ xs.push(2); }} if xs[0] > 0 {{ 1 }} else {{ 2 }}")).1), (2, 1, 0));
    ok(&format!("{XS} match line.parse_int() {{ Some(n) => {{ xs.push(n); }} None => {{ xs.push(0); }} }} if xs[0] > 0 {{ 1 }} else {{ 2 }}"));
    // 一支加两个、一支加一个：出来以后至少一个、最多两个。取第 0 个行，取第 1 个不行；再加两个行，三个不行。
    let uneven = format!("{XS} if line.is_empty() {{ xs.push(1); xs.push(2); }} else {{ xs.push(3); }}");
    ok(&format!("{uneven} if xs[0] > 0 {{ 1 }} else {{ 2 }}"));
    assert_eq!(no(&format!("{uneven} if xs[1] > 0 {{ 1 }} else {{ 2 }}")), BEYOND);
    assert_eq!(whats(&ok(&format!("{uneven} xs.push(4); xs.push(5); xs.len()")).1).0, 5);
    assert_eq!(no(&format!("{uneven} xs.push(4); xs.push(5); xs.push(6); xs.len()")), FULL);
    // 只有一支加了：出来以后可能一个都没有。
    assert_eq!(no(&format!("{XS} if line.is_empty() {{ xs.push(1); }} if xs[0] > 0 {{ 1 }} else {{ 2 }}")), BEYOND);
    // 离开了的那一支不算。
    ok(&format!("{XS} if line.is_empty() {{ return 0; }} xs.push(1); if xs[0] > 0 {{ 1 }} else {{ 2 }}"));

    // 取出来的数什么范围都可能：它是从缓冲区里来的，缓冲区里的东西只照类型记。要算它，先限住。
    assert_eq!(no(&format!("{XS} xs.push(line.len()); xs[0] + 1")), "这里可能算出超出 Int 范围的数");
    ok(&format!("{XS} xs.push(line.len()); let v = xs[0]; if v < 0 || v > 64 {{ return 0; }} v + 1"));
    // 取出来的数当下标：当场比一遍。
    ok(&format!("{XS} xs.push(line.len()); let at = xs[0]; if at < 0 || at >= xs.len() {{ return 0; }} if xs[at] > 0 {{ 1 }} else {{ 2 }}"));
    assert_eq!(no(&format!("{XS} xs.push(line.len()); let at = xs[0]; if xs[at] > 0 {{ 1 }} else {{ 2 }}")), "下标可能是负数");
    // 改：下标要在已经放进去的里面，和取是同一条规矩。
    assert_eq!(no(&format!("{XS} xs.push(line.len()); xs[1] = 0; xs.len()")), "要改的下标可能超出缓冲区 `xs` 现在的长度：改的只能是已经放进去的成员");
    assert_eq!(no(&format!("{XS} xs.push(line.len()); xs[0 - 1] = 0; xs.len()")), "下标可能是负数");
    assert_eq!(no(&format!("{XS} xs.push(line.len()); xs[4] = 0; xs.len()")), "下标超出了缓冲区 `xs` 的长度：它最多 4 个成员，下标最大到 3");

    // 内存：照最多几个成员记，声明的地方记一份；那个空的 `[]` 不占。一段文字 16 字节，(Str, Int) 24 字节，Bool 8 字节。
    assert_eq!(ok("let mut ws: [Str; max 4096] = []; for w in line.split(\" \") { if ws.len() < 4096 { ws.push(w); } } ws.len()").0.bytes, 4096 * 16);
    assert_eq!(ok("let mut ws: [(Str, Int); max 10] = []; ws.push((line, 1)); let mut vs: [Bool; max 3] = []; vs.push(true); ws.len() + vs.len()").0.bytes, 240 + 24);
    // 最多 65,536 个：一段文字一个的话是 1 MB。
    assert_eq!(ok("let mut ws: [Str; max 65536] = []; ws.push(line); ws.len()").0.bytes, 1 << 20);
    // 函数里的缓冲区：每次调用都是新的、空的；内存只记一份。带不带契约都一样。
    let count = |head: &str| format!("fn count({head}) -> Int {{ let mut seen: [Str; max 8] = []; for w in l.split(\" \") {{ if seen.len() < 8 {{ seen.push(w); }} }} seen.len() }}");
    for head in ["l: Str", "l: Str max 64"] {
        let (measured, program) = probe(&count(head), "count(line) + count(\"a b\")").unwrap_or_else(|d| panic!("{head}: {}", d.msg));
        assert_eq!((measured.bytes, whats(&program)), (128, (1, 0, 0)), "{head}");
    }

    // 契约：用了缓冲区就要写内存预算，卡片上照旧写着「下标不会越界」。
    let text = |budget: &str| format!("probe t(line: Str max 64) -> Int budget {budget} total {{ {XS} xs.push(line.len()); xs.push(7); xs[1] = xs[0]; if xs[1] > xs.len() {{ 1 }} else {{ 2 }} }}");
    let (_, card, bounds) = check_source(&text("steps 20, bytes 32"), None).unwrap_or_else(|d| panic!("{}", d.msg));
    assert_eq!((bounds.steps(), bounds.bytes(), bounds.arrays()), (20, 32, 32));
    assert!(wye_bounds::card(&card, &bounds).ends_with("\n  一定终止：循环都有上界；不会除以零，算术不会溢出，下标不会越界\n"));
    assert_eq!(check_source(&text("steps 20"), None).unwrap_err().msg, "契约里没有写内存预算");
    assert_eq!(check_source(&text("steps 20, bytes 31"), None).unwrap_err().msg, "数组最多要占 32 字节，契约只给了 31 字节");
    assert_eq!(check_source(&text("steps 19, bytes 32"), None).unwrap_err().msg, "最坏要 20 步，契约只给了 19 步");
}

/// 按字节看文字（S22）：问长度、取一个字节、切一段，各是 1 步，都不扫文字。
/// 切出来的那一段：要的字节数说得出比原文短，就照要的字节数算（它可以和别的一段重叠，不能记在原文名下摊着算）；
/// 说不出，就和 `trim` 一样当成原文的一部分。
#[test]
fn looking_at_bytes_is_a_node_each_and_no_scan() {
    let read = 74 * 64 + 63 + 1024;
    // 问长度：语句 1 + if 1 + 比较 1 + len 1 + 变量 1 + 数 1；结论 1。和 is_empty 一样不扫。
    assert_eq!(steps(READS, &format!("{READ} if text.len() > 3 {{ }} {PASS}")), from_grains(read + 7 * 64));
    // 取一个字节。里面的 if 是块的值：if 1 + 比较 1 + 下标 1 + 里面的数 1 + 字节 1 + 离开 4。被取下标的那个变量不是一个表达式，不另算。
    let byte = |c: &str| format!("{READ} if text.len() > 3 {{ if text[3] == {c} {{ {HIT} }} }} {PASS}");
    assert_eq!(steps(READS, &byte("b'x'")), from_grains(read + (6 + 9 + 1) * 64));
    // 字节的字面量就是一个数：写 b'x' 和写 120 打出来的包一个字节不差。
    let package = |body: &str| wye_core::pack::encode(&proved("", READS, body).unwrap().1).unwrap();
    assert_eq!(package(&byte("b'x'")), package(&byte("120")));
    assert_eq!(package(&byte("b'\\n'")), package(&byte("10")));
    assert_ne!(package(&byte("b'x'")), package(&byte("121")));

    // 切一段。let … else：语句 1 + 模式 2 + 调用 1 + 变量 1 + 两个数 2 + else 里 4；if：语句 1 + if 1 + 比较 1 + 变量 1 + 文字 1 + 离开 4；结论 1。
    let cut = |len: &str| steps(READS, &format!("{READ} let Some(head) = text.substr(0, {len}) else {{ {LEAVE} }}; if head == \"root\" {{ {HIT} }} {PASS}"));
    // 要 4 个字节：切出来的最长 4 个字节，比一次扫 4 + 4 个字节。
    assert_eq!(cut("4"), from_grains(read + 21 * 64 + 63 + 4 + 4));
    assert_eq!(cut("1023"), from_grains(read + 21 * 64 + 63 + 1023 + 4));
    // 要的不比原文短：当成原文的一部分，比一次按原文的 1024 个字节收。再多要也是这个数。
    assert_eq!(cut("1024"), from_grains(read + 21 * 64 + 63 + 1024 + 4));
    assert_eq!(cut("99999"), cut("1024"));
    // 要的是负数：一定是 None，切出来的当成空的。负号自己是一个节点，多 1 步。
    assert_eq!(cut("-1"), from_grains(read + 22 * 64 + 63 + 4));
    // 从哪里开始不影响价钱。
    let from = |start: &str| steps(READS, &format!("{READ} let Some(head) = text.substr({start}, 4) else {{ {LEAVE} }}; if head == \"root\" {{ {HIT} }} {PASS}"));
    assert_eq!((from("1020"), from("5000"), from("-5")), (cut("4"), cut("4"), cut("4") + 1));

    // 要多少是算出来的：照它的上界。for：语句 1 + 两个数 2；每圈：圈 1 + 模式 1；let … else：语句 1 + 模式 2 + 调用 1 + 变量 1 + 两个变量 2 + else 里 2（语句、continue）；
    // if 是块的值：if 1 + 比较 1 + 变量 1 + 文字 1 + 离开 4。n 最大是 8：每圈比一次扫 8 + 4 个字节。9 圈，每一圈都照最长的算——
    // 这几段是重叠的（第 n 段是 [n, 2n)），不是“各段加起来不超过原文”。
    let sliding = format!("{READ} for n in 0..9 {{ let Some(head) = text.substr(n, n) else {{ continue; }}; if head == \"root\" {{ {HIT} }} }} {PASS}");
    assert_eq!(steps(READS, &sliding), from_grains(read + (3 + 9 * (2 + 9 + 8) + 1) * 64 + 9 * (63 + 8 + 4)));

    // 一个字节一个字节地走每一行：不摊。for：语句 1 + lines 1 + 变量 1，切一遍扫 1024 个字节；1024 个字节最多 1025 行。
    // 每行：圈 1 + 模式 1；里面的 for：语句 1 + 数 1 + len 1 + 变量 1；里面每圈：圈 1 + 模式 1 + if 1 + 比较 1 + 下标 1 + 变量 1 + 字节 1 + 离开 4，
    // 最多 1024 圈——每一行都照最长的算。按分隔符切的时候“各段加起来不超过原文”，按字节走没有这一条。
    let walk = |guard: &str| steps(READS, &format!("{READ} for line in text.lines() {{ {guard} for i in 0..line.len() {{ if line[i] == b'x' {{ {HIT} }} }} }} {PASS}"));
    assert_eq!(walk(""), from_grains(read + 63 + 1024 + (3 + 1025 * (2 + 4 + 1024 * 11) + 1) * 64));
    // 所以先把长的行挡住：if 语句 1 + if 1 + 比较 1 + len 1 + 变量 1 + 数 1 + 里面 2（语句、continue）。之后每行最多 16 圈。
    assert_eq!(walk("if line.len() > 16 { continue; }"), from_grains(read + 63 + 1024 + (3 + 1025 * (2 + 8 + 4 + 16 * 11) + 1) * 64));

    // 取出来的字节在 0 到 255 之间，长度在 0 到最长之间：后面的算术照这个范围核对。
    let sum = |by: &str| format!("{READ} if text.len() > 0 {{ let wide = text[0] * {by}; if wide > 0 {{ }} }} {PASS}");
    assert!(worst(READS, &sum("36028797018963968")).is_ok(), "255 × 2^55 装得下");
    assert!(refused(READS, &sum("72057594037927936")).contains("超出 Int 范围"), "255 × 2^56 装不下");
    let long = |by: &str| format!("{READ} let wide = text.len() * {by}; if wide > 0 {{ }} {PASS}");
    assert!(worst(READS, &long("4503599627370496")).is_ok(), "1024 × 2^52 装得下");
    assert!(refused(READS, &long("9007199254740992")).contains("超出 Int 范围"), "1024 × 2^53 装不下");
}

/// 取字节的下标不会越界。文字有多长，核对的时候只知道“最多多少”，所以取之前总要先看够不够长：
/// 靠的是一条理由（下标 − 长度 + 1 <= 0），挂在取下标的那个式子上；线性式子里文字变量的编号代表它的长度（字节数）。
#[test]
fn a_byte_index_is_shown_to_be_inside_the_text() {
    use wye_core::ir::What;
    let whats = |body: &str| proved("", READS, &format!("{READ} {body} {PASS}")).unwrap_or_else(|d| panic!("{body}\n{}", d.msg)).1.proofs.iter().map(|p| p.what).collect::<Vec<_>>();
    let no = |body: &str| refused(READS, &format!("{READ} {body} {PASS}"));
    let take = |i: &str| format!("if text[{i}] == b'x' {{ {HIT} }}");
    assert_eq!(no(&take("0")), "下标可能超出文字 `text` 的长度：它最多 1024 个字节，可能比这短");
    assert_eq!(whats(&format!("if text.len() > 0 {{ {} }}", take("0"))), [What::Index]);
    assert_eq!(whats(&format!("if text.len() < 4 {{ {LEAVE} }} {}", take("3"))), [What::Index]);
    assert_eq!(whats(&format!("if text.len() == 4 {{ {} }}", take("3"))), [What::Index]);
    assert_eq!(whats(&format!("if 3 < text.len() {{ {} }}", take("3"))), [What::Index]);
    assert_eq!(whats(&format!("if text.len() > 3 && text[3] == b'x' {{ {HIT} }}")), [What::Index]);
    assert_eq!(whats(&format!("if text.len() < 4 || text[3] == b'x' {{ {HIT} }}")), [What::Index]);
    assert!(no(&format!("if text.len() < 3 {{ {LEAVE} }} {}", take("3"))).contains("下标可能超出文字 `text` 的长度"));
    // 怎么都够不着的：不是“可能”，是一定。判断过长度以后，“最多多少”也跟着收窄。
    assert_eq!(no(&take("1024")), "下标超出了文字 `text` 的长度：它最多 1024 个字节，下标最大到 1023");
    assert_eq!(no(&format!("if text.len() > 8 {{ {LEAVE} }} {}", take("8"))), "下标超出了文字 `text` 的长度：它最多 8 个字节，下标最大到 7");
    assert_eq!(no(&take("-1")), "下标可能是负数");
    // 条件里没有离开，出了 if 就不算数；看的是另一段文字的长度，不算数——哪怕那一段是从这一段里切出来的。
    assert!(no(&format!("if text.len() > 3 {{ }} {}", take("3"))).contains("可能比这短"));
    assert!(no(&format!("let other = text.trim(); if other.len() > 3 {{ {} }}", take("3"))).contains("可能比这短"));

    // 卡片上那半句「下标不会越界」：只取文字的字节、没有数组的程序也有；只问长度、不取字节的没有。
    let card = |body: &str| check_source(&program(&format!("{READS} budget steps 100_000, bytes 1K total"), &format!("{READ} {body} {PASS}")), None).map(|(_, card, bounds)| wye_bounds::card(&card, &bounds)).unwrap_or_else(|d| panic!("{body}\n{}", d.msg));
    assert!(card(&format!("if text.len() > 0 {{ {} }}", take("0"))).ends_with("  内存：最多读进 1 KB 文件内容，预算 1 KB\n  一定终止：循环都有上界；不会除以零，算术不会溢出，下标不会越界\n"));
    assert!(card(&format!("if text.len() > 0 {{ {HIT} }}")).ends_with("  一定终止：循环都有上界；不会除以零，算术不会溢出\n"));

    // 下标是循环变量：i 比长度小。一条理由。
    assert_eq!(whats(&format!("for i in 0..text.len() {{ {} }}", take("i"))), [What::Index]);
    // 往后多看一个要另外判断；往前多看一个，第一圈就是负数。
    assert!(no(&format!("for i in 0..text.len() {{ {} }}", take("i + 1"))).contains("下标可能超出文字 `text` 的长度"));
    assert_eq!(whats(&format!("for i in 0..text.len() {{ if i + 1 < text.len() {{ {} }} }}", take("i + 1"))), [What::Index]);
    assert_eq!(no(&format!("for i in 0..text.len() {{ {} }}", take("i - 1"))), "下标可能是负数");
    assert_eq!(whats(&format!("for i in 1..text.len() {{ if text[i - 1] == text[i] {{ {HIT} }} }}")), [What::Index, What::Index]);
    assert!(no(&format!("for i in 0..text.len() + 1 {{ {} }}", take("i"))).contains("下标可能超出文字 `text` 的长度"));
    // 长度先放进变量：这个变量就是长度。最后一个字节：长度减一，减出来可能是 -1，先挡住。
    assert_eq!(whats(&format!("let n = text.len(); if n < 4 {{ {LEAVE} }} {}", take("3"))), [What::Index]);
    assert_eq!(whats(&format!("let last = text.len() - 1; if last < 0 {{ {LEAVE} }} {}", take("last"))), [What::Index]);
    assert_eq!(no(&format!("let last = text.len() - 1; {}", take("last"))), "下标可能是负数");

    // 循环里记下位置，后面的圈里拿它去取（S19）：靠一条循环不变式（at − i <= 0），前端自己找到。
    let cursor = format!("let mut at = 0; for i in 0..text.len() {{ if text[i] == b'=' {{ at = i; }} {} }}", take("at"));
    let (_, program) = proved("", READS, &format!("{READ} {cursor} {PASS}")).unwrap_or_else(|d| panic!("{}", d.msg));
    assert!(program.moving && program.invariants.len() == 1, "{:?}", program.invariants);
    assert_eq!(program.proofs.iter().filter(|p| p.what == What::Index).count(), 2);
    // 出了循环才用到的位置：现在找不到不变式（找，只替循环里面过不了的地方找），拒。和数组一样，不是文字才有的事。
    let after = format!("if text.len() < 1 {{ {LEAVE} }} let mut at = 0; for i in 0..text.len() {{ if text[i] == b'=' {{ at = i; }} }} {}", take("at"));
    assert!(no(&after).contains("下标可能超出文字 `text` 的长度"));

    // 函数里也一样。带契约的函数单独核对：参数最长多少是契约说的，够不够长还是要自己判断。
    let first = |head: &str, guard: &str| format!("fn first({head}) -> Int {{ {guard} t[0] }}");
    let call = format!("{READ} if first(text) + first(text.trim()) > 0 {{ }} {PASS}");
    let inside = |fns: &str| proved(fns, READS, &call).map(|(_, program)| program.proofs.iter().map(|p| p.what).collect::<Vec<_>>()).map_err(|d| d.msg);
    assert_eq!(inside(&first("t: Str max 1K", "if t.len() < 1 { return -1; }")), Ok(vec![What::Index]));
    assert_eq!(inside(&first("t: Str max 1K", "")), Err("下标可能超出文字 `t` 的长度：它最多 1024 个字节，可能比这短".to_string()));
    // 不带契约的在调用的地方算：两处调用，理由还是挂在函数里的那一个式子上，一条。
    assert_eq!(inside(&first("t: Str", "if t.len() < 1 { return -1; }")), Ok(vec![What::Index]));
    assert_eq!(inside(&first("t: Str", "")), Err("下标可能超出文字 `t` 的长度：它最多 1024 个字节，可能比这短".to_string()));
}

/// 修复（S15、S18）：动一次手和看一次一样，另收 64 步；别的照价目表，回执不另收。修复也必须写预算和 total。
#[test]
fn an_action_costs_a_system_call() {
    let fix = |contract: &str, body: &str| format!("fix t() -> Outcome tightens \"/etc/a\" {contract} {{ {body} }}");
    let measured = |body: &str| {
        let mut core = wye_types::check_source(&fix("", body)).unwrap_or_else(|d| panic!("{body}\n{}", d.msg));
        wye_perms::check(&core).unwrap_or_else(|d| panic!("{body}\n{}", d.msg));
        wye_bounds::prove(&mut core).unwrap();
        measure(&core).unwrap_or_else(|d| panic!("{body}\n{}", d.msg))
    };
    let three = "match fs::tighten(\"/etc/a\") { Ok(Some(c)) => Outcome::done(c, \"d\"), Ok(None) => Outcome::nothing(\"n\"), Err(_) => Outcome::failed(\"f\") }";
    // match 1、调用 1、路径 1、碰系统 64；三支的模式 3、2、2；最贵的一支 3（调用、回执、说明）。
    assert_eq!(measured(three), Measured { steps: 67 + 7 + 3, bytes: 0 });
    // let … else：语句 1、调用 1、路径 1、碰系统 64、模式 2、else 里 4（语句、return、调用、说明）；
    // 然后 match 1、变量 1、两支的模式 2、1、贵的那一支 3。
    let two = "let Ok(c) = fs::tighten(\"/etc/a\") else { return Outcome::failed(\"f\"); }; match c { Some(c) => Outcome::done(c, \"d\"), None => Outcome::nothing(\"n\") }";
    assert_eq!(measured(two).steps, 73 + 8);
    // 两份回执并成一份：多一次调用、多一个变量。前一句 73（模式是 Ok(Some(c))，3 个节点，多 1）+ 1；
    // 后面 match 67、模式 7、最贵的一支 5（done、with、两个变量、说明）。
    let both = "let Ok(Some(c)) = fs::tighten(\"/etc/a\") else { return Outcome::nothing(\"n\"); }; match fs::tighten(\"/etc/b\") { Ok(Some(d)) => Outcome::done(c.with(d), \"dd\"), Ok(None) => Outcome::done(c, \"d\"), Err(_) => Outcome::reverted(c, \"r\") }";
    let mut core = wye_types::check_source(&format!("fix t() -> Outcome tightens \"/etc/a\", \"/etc/b\" {{ {both} }}")).unwrap();
    wye_bounds::prove(&mut core).unwrap();
    assert_eq!(measure(&core).unwrap().steps, 74 + 67 + 7 + 5);
    // 第二种动作一个价。
    let mut core = wye_types::check_source(&format!("fix t() -> Outcome demotes \"/etc/a\" {{ {} }}", three.replace("tighten", "demote"))).unwrap();
    wye_bounds::prove(&mut core).unwrap();
    assert_eq!(measure(&core).unwrap(), Measured { steps: 77, bytes: 0 });
    // 先看再改：各收各的 64。if 语句：语句 1、if 1、`!` 1、调用 1、路径 1、碰系统 64、里面那句 4。
    let look = format!("fix t() -> Outcome stats \"/etc/a\" tightens \"/etc/a\" budget steps 150 total {{ if !fs::exists(\"/etc/a\") {{ return Outcome::nothing(\"没有\"); }} {three} }}");
    let (_, _, bounds) = check_source(&look, None).unwrap();
    assert_eq!((bounds.steps(), bounds.bytes()), (73 + 77, 0));
    assert!(check_source(&look.replace("steps 150", "steps 149"), None).unwrap_err().msg.contains("契约只给了 149 步"));
    // 预算和 total 一样要写；没写时给出该写的数。
    let d = check_source(&fix("total", three), None).unwrap_err();
    assert!(d.msg.contains("契约里没有写步数预算") && d.hint.unwrap().contains("budget steps 77"));
    assert!(check_source(&fix("budget steps 77", three), None).unwrap_err().msg.contains("没有写 total"));
    assert!(check_source(&fix("budget steps 77 total", three), None).is_ok());
    // 动作不读内容：不用写 bytes。
    assert_eq!(check_source(&fix("budget steps 77 total", three), None).unwrap().2.budget_bytes(), None);
}

/// 自己定义的类型：造一个值 1 步加各个成员，取成员 1 步，模式每个节点 1 步——和元组、Option 一个价。
/// 成员里的数带着自己的范围走；内存照成员加起来算。
#[test]
fn own_types_cost_what_tuples_cost_and_carry_their_ranges() {
    let types = "enum Kind { Nil, Num(Int), Name(Str), Both(Str, Int) } struct Token { kind: Kind, at: Int }";
    let measured = |contract: &str, body: &str| with_fns(types, contract, body).unwrap_or_else(|d| panic!("{body}\n{}", d.msg));
    let steps = |body: &str| measured("", body).steps;
    // 两个 let 各 5（语句、模式、造值、两个成员）；拆开的 let 5（语句、模式三个节点、变量）；if 6（语句、if、比较、变量、取成员、变量）；
    // match：语句 1、match 1、变量 1、四支的模式 1 + 2 + 2 + 3、最贵的那一支 8（块、if、&&、调用、变量、比较、变量、数）；结论 1。
    let body = "let k = Kind::Both(\"a\", 2); let t = Token { kind: k, at: 7 }; let Token { kind: inner, at: pos } = t; if pos > t.at { } match inner { Kind::Nil => {} Kind::Num(n) => { if n > 0 { } } Kind::Name(s) => { if s.is_empty() { } } Kind::Both(s, n) => { if s.is_empty() && n > 0 { } } }";
    assert_eq!(steps(&format!("{body} {PASS}")), 5 + 5 + 5 + 6 + (3 + 8 + 8) + 1);

    // 成员里的数带着范围：拿它当圈数，和直接写那个数只差“取成员、变量”换掉“数”的那 1 步。
    let looped = |top: &str, at: u32| steps(&format!("let t = Token {{ kind: Kind::Nil, at: {at} }}; match t.kind {{ _ => {{}} }} for i in 0..{top} {{ if i > 5 {{ {HIT} }} }} {PASS}"));
    for at in [3, 10] {
        assert_eq!(looped("t.at", at) - looped(&at.to_string(), at), 1, "{at}");
    }
    assert!(looped("t.at", 10) > looped("t.at", 3));
    // 变体带着的数也一样：从 match 里拿出来还是那个范围。
    let inside = |n: u32, top: &str| steps(&format!("let t = Token {{ kind: Kind::Num({n}), at: 1 }}; if t.at > 0 {{ }} match t.kind {{ Kind::Num(n) => {{ for i in 0..{top} {{ if i > n {{ {HIT} }} }} }} _ => {{}} }} {PASS}"));
    assert_eq!(inside(4, "n"), inside(4, "4"));
    assert!(inside(9, "n") > inside(4, "n"));
    // 函数交出来的值，成员的范围跟着这一次的参数走：比直接写 3 多出调用 1、参数 1、函数体 4（造值、造 Kind::Nil、变量、取成员换掉数以后再多 1）。
    let made = format!("{types} fn at(n: Int) -> Token {{ Token {{ kind: Kind::Nil, at: n }} }}");
    let called = |top: &str| with_fns(&made, "", &format!("match at(1).kind {{ _ => {{}} }} for i in 0..{top} {{ if i > 5 {{ {HIT} }} }} {PASS}")).unwrap_or_else(|d| panic!("{top}\n{}", d.msg)).steps;
    assert_eq!(called("at(3).at") - called("3"), 1 + 1 + 3 + 1 - 1);

    // 文件里读出来的数放进成员，还是没有范围；先限住再放进去就行。
    let from_file = |guard: &str| with_fns(types, READS, &format!("{READ} {NUM} {guard} let t = Token {{ kind: Kind::Nil, at: n }}; match t.kind {{ _ => {{}} }} for i in 0..t.at {{ if i > 5 {{ {HIT} }} }} {PASS}"));
    assert!(from_file("").unwrap_err().msg.contains("这个循环要转多少圈，算不出来"));
    assert!(from_file("if n < 0 || n > 9 { return Finding::skipped(\"太大\"); }").is_ok());
    // 成员不跟着 if 收窄（收窄的只有不可变的 Int 变量）：先拿到变量里。
    let narrowed = |take: &str, top: &str| with_fns(types, READS, &format!("{READ} {NUM} let t = Token {{ kind: Kind::Nil, at: n }}; match t.kind {{ _ => {{}} }} {take} if {top} >= 0 && {top} < 10 {{ for i in 0..{top} {{ if i > 5 {{ {HIT} }} }} }} {PASS}"));
    assert!(narrowed("", "t.at").unwrap_err().msg.contains("这个循环要转多少圈，算不出来"));
    assert!(narrowed("let at = t.at;", "at").is_ok());

    // 内存：各个成员加起来（不止一种情况的取最宽的那一种），再加 8——只有一种情况的 struct 也加。
    // Kind：最宽的是 Both（文字 16、数 8），加 8 是 32；Token：32 + 8，再加 8 是 48。变量 2 × 48，写出来的数组 2 × 48。
    assert_eq!(measured("", &format!("let a = [Token {{ kind: Kind::Nil, at: 1 }}, Token {{ kind: Kind::Num(2), at: 2 }}]; for t in a {{ match t.kind {{ _ => {{}} }} if t.at > 0 {{ }} }} {PASS}")).bytes, 96 + 96);
    // 只有一个成员的类型一个套一个，账上每套一层多 8 字节：A 16，B 24，C 32；变量和写出来的数组各 1 × 32。
    assert_eq!(with_fns("struct Aa { n: Int } struct Bb { a: Aa } struct Cc { b: Bb }", "", &format!("let xs = [Cc {{ b: Bb {{ a: Aa {{ n: 1 }} }} }}]; for c in xs {{ if c.b.a.n > 0 {{ }} }} {PASS}")).unwrap().bytes, 32 + 32);
}

/// 调用自己的函数（S25）。它带着契约，单独核对一次，函数体只走一遍：
///
/// - 函数体里调用自己的那一处：调用 1 步、各个参数照算，再加“次数用完时交出的那个值”的步数（次数用完了，算的就是它）；
///   交回来的值只知道类型和 `ensures`；
/// - 从外面调用一次：调用 1 步、各个参数照算，再加 **最多走几遍 × 函数体走一遍最坏多少步**。
///
/// 和深度的范围没有关系（深度只管同一时刻有几层），和这一次给的参数也没有关系。
#[test]
fn a_function_that_calls_itself_costs_its_body_times_its_calls() {
    let probe = |fns: &str, body: &str| {
        let text = format!("{fns} probe p(a: Str max 64) -> Int {{ {body} }}");
        let mut core = wye_types::check_source(&text).unwrap_or_else(|d| panic!("{text}\n{}", d.msg));
        wye_bounds::prove(&mut core)?;
        measure(&core).map(|m| (m, text))
    };
    let steps = |fns: &str, body: &str| probe(fns, body).unwrap_or_else(|d| panic!("{fns}\n{body}\n{}", d.msg)).0.steps;
    let down = "fn down(n: Int, depth: Int) -> Int requires n >= 0 && n <= 100 && depth >= 0 && depth <= 8 decreases depth calls 16 else 0 { if depth <= 0 { return n; } down(n, depth - 1) }";
    // 函数体走一遍：头一句是 语句 1、if 1、比较 3、那一支里 语句 1、return 1、n 1，一共 8 步；
    // 最后调用自己：调用 1、n 1、depth - 1 是 3，再加次数用完时交出的那个 0 的 1 步，一共 6 步。14 步。
    // 从外面调用：调用 1、a.len() 2、8 是 1，一共 4 步，再加 16 遍。
    assert_eq!(steps(down, "down(a.len(), 8)"), 4 + 16 * 14);
    // 给的深度小一点、别的参数换一个数，都是这个数：账是照契约里最坏的算的。
    // if 1、a.is_empty() 2、调用 3 步加 16 遍；else 那一支便宜。
    assert_eq!(steps(down, "if a.is_empty() { down(7, 0) } else { 0 }"), 6 + 16 * 14);
    // 深度的范围写到最大，步数不变。
    assert_eq!(steps(&down.replace("depth <= 8", "depth <= 64"), "down(a.len(), 64)"), 4 + 16 * 14);
    // 步数跟着“最多走几遍”走。
    assert_eq!(steps(&down.replace("calls 16", "calls 1"), "down(a.len(), 8)"), 4 + 14);
    assert_eq!(steps(&down.replace("calls 16", "calls 1_048_576"), "down(a.len(), 8)"), 4 + 1_048_576 * 14);
    // 从外面调用两次，各有各的次数：if 1、比较 1、两次各 4 步加 16 遍；贵的是 else 那一支，它的块也是一个节点，2 步。
    assert_eq!(steps(down, "if down(a.len(), 8) > down(a.len(), 3) { 1 } else { 0 }"), 4 + 2 * (4 + 16 * 14));
    // 它交出来的有一路是调用自己交回来的，没有写 ensures 就什么数都可能：外面拿去接着算被拒。
    assert_eq!(probe(down, "down(a.len(), 8) + 1").unwrap_err().msg, "这里可能算出超出 Int 范围的数");
    // 次数用完时交出的值不止一步的，每处调用自己都照它算：`-1` 是 2 步（负号、数字），(0, 0) 是 3 步。
    assert_eq!(steps(&down.replace("else 0", "else -1"), "down(a.len(), 8)"), 4 + 16 * 15);
    let pair = "fn pair(n: Int, depth: Int) -> (Int, Int) requires n >= 0 && n <= 100 && depth >= 0 && depth <= 8 decreases depth calls 16 else (0, 0) { if depth <= 0 { return (n, n); } pair(n, depth - 1) }";
    // 函数体：语句 1、if 1、比较 3、那一支 语句 1、return 1、元组 3；调用自己 5 步加那个值 3 步。18 步。
    // 探针：语句 1、模式 3、调用 4 步加 16 遍；最后 if 1、比较 3、else 那一支 2。
    assert_eq!(steps(pair, "let (x, y) = pair(a.len(), 8); if x > y { 1 } else { 0 }"), 8 + 16 * 18 + 6);

    // 收文字的：函数体里扫这段文字，每走一遍都照参数上写的最长长度收——不摊，也不看这一次给的有多长。
    let scan = "fn scan(t: Str max 64, depth: Int) -> Int requires depth >= 0 && depth <= 8 decreases depth calls 16 else 0 { if depth <= 0 { if t == \"x\" { return 1; } return 0; } scan(t, depth - 1) }";
    // 函数体：语句 1、if 1、比较 3；那一支里 语句 1、if 1、比较 3（扫 63 + 64 + 1 粒）、return 1 2 步 加语句 1，再 语句 1、return 0 2 步；调用自己 5 + 1。
    let body = (5 + (1 + 1 + 3 + 3) + 3 + 6) * 64 + 63 + 64 + 1;
    assert_eq!(steps(scan, "scan(a, 8)"), from_grains(3 * 64 + 16 * body));
    // 给一段写在程序里的两个字节的文字，还是照 64 字节收：if 1、a.is_empty() 2、调用 3、16 遍；else 那一支便宜。
    assert_eq!(steps(scan, "if a.is_empty() { scan(\"ab\", 8) } else { 0 }"), from_grains(6 * 64 + 16 * body));
    // 给的文字可能比参数上写的长，照旧拒。
    assert_eq!(probe(&scan.replace("max 64", "max 32"), "scan(a, 8)").unwrap_err().msg, "函数 `scan` 的参数 `t` 最长 32 字节，这里给的文字可能有 64 字节");

    // 调用自己交回来的数只知道类型：接着算就被拒；写了 ensures，就照 ensures。
    let count = |ensures: &str, cap: &str| format!("fn count(n: Int, depth: Int) -> Int requires n >= 0 && n <= 100 && depth >= 0 && depth <= 8 {ensures} decreases depth calls 16 else 0 {{ if depth <= 0 {{ return 0; }} let rest = count(n, depth - 1); {cap} rest + 1 }}");
    let d = probe(&count("", ""), "count(a.len(), 8)").unwrap_err();
    assert_eq!(d.msg, "这里可能算出超出 Int 范围的数");
    // 保证是归纳着核对的：里面那一层交回来的在 0 到 9 之间，这一层交出去的也得在。不把 9 拦住，交出去的就可能是 10。
    let d = probe(&count("ensures result >= 0 && result <= 9", ""), "count(a.len(), 8)").unwrap_err();
    assert_eq!(d.msg, "函数 `count` 交出来的可能是 0 到 10 之间的数，ensures 保证的却是 0 到 9 之间的数");
    // 函数体：头一句 8 步；第二句 语句 1、模式 1、调用自己 5 + 1，8 步；第三句 语句 1、if 1、比较 3、那一支 3，8 步；最后的加法 3 步。27 步。
    let kept = count("ensures result >= 0 && result <= 9", "if rest >= 9 { return 9; }");
    assert_eq!(steps(&kept, "count(a.len(), 8)"), 4 + 16 * 27);
    // 外面拿到的是算出来的范围（0 到 9）：拿它当圈数，最多 9 圈，一圈 2 步。for 1、起点的 0、调用 4 步加 16 遍、最后的 0。
    assert_eq!(steps(&kept, "for _ in 0..count(a.len(), 8) { } 0"), 2 + 4 + 16 * 27 + 9 * 2 + 1);
    // 次数用完时交出的值也要守保证，也并在“可能交出来的”里面。
    let d = probe(&kept.replace("else 0", "else 10"), "count(a.len(), 8)").unwrap_err();
    assert_eq!(d.msg, "calls … else 后面的值是 10，ensures 保证的却是 0 到 9 之间的数");
    let wide = count("ensures result >= -5 && result <= 9", "if rest >= 9 { return 9; }").replace("else 0", "else -5").replace("if depth <= 0 { return 0; }", "if depth <= 0 { return 3; }");
    // 算出来的范围是 -5 到 9：-5 是次数用完时的那个值带进来的。加 10 不会是负的，所以拿来当圈数过得去，最多 19 圈。
    // 函数体多 1 步（`-5` 是 2 步）。for 1、起点的 0；终点是 加 1、调用 4 步加 16 遍、10 是 1；19 圈；最后的 0。
    assert_eq!(steps(&wide, "for _ in 0..count(a.len(), 8) + 10 { } 0"), 2 + (1 + 4 + 16 * 28 + 1) + 19 * 2 + 1);

    // 深度：每一处调用自己，给的深度都要还在 requires 写的范围里——所以要先看它还够不够减。
    let unguarded = down.replace("if depth <= 0 { return n; }", "if n <= 0 { return n; }");
    let (d, text) = (probe(&unguarded, "down(a.len(), 8)").unwrap_err(), unguarded.clone());
    assert_eq!(d.msg, "调用自己的时候，深度 `depth` 可能减到 -1 到 7 之间的数，requires 里写的是 0 到 8 之间的数");
    assert!(d.hint.as_deref().unwrap().contains("if depth <= 0 { return …; }"), "{:?}", d.hint);
    assert_eq!((d.span.start as usize, d.via), (text.find("depth - 1").unwrap(), None));
    // `==` 不收窄范围。
    assert!(probe(&down.replace("depth <= 0 {", "depth == 0 {"), "down(a.len(), 8)").is_err());
    // 下限不是 0 的，照它的下限看。
    let from_one = down.replace("depth >= 0", "depth >= 1");
    assert!(probe(&from_one, "down(a.len(), 8)").is_err());
    assert_eq!(steps(&from_one.replace("depth <= 0 {", "depth <= 1 {"), "down(a.len(), 8)"), 4 + 16 * 14);
    // 从外面给的深度也照 requires 核对。
    assert_eq!(probe(down, "down(a.len(), 9)").unwrap_err().msg, "函数 `down` 要求参数 `depth` 是 0 到 8 之间的数，这里给的可能是 9");
    // 别的参数，调用自己的时候也要满足 requires。
    assert_eq!(probe(&down.replace("down(n, depth - 1)", "down(n + 1, depth - 1)"), "down(a.len(), 8)").unwrap_err().msg, "函数 `down` 要求参数 `n` 是 0 到 100 之间的数，这里给的可能是 1 到 101 之间的数");
    assert_eq!(steps(&down.replace("down(n, depth - 1)", "if n >= 100 { return n; } down(n + 1, depth - 1)"), "down(a.len(), 8)"), 4 + 16 * (14 + 8 + 2));
}

/// 调用自己的函数里的数组：同一时刻有几层在跑，就有几份。
#[test]
fn arrays_in_a_function_that_calls_itself_count_once_per_level() {
    let bytes = |top: u32, entry: u32| {
        let text = format!("fn down(n: Int, depth: Int) -> Int requires n >= 0 && n <= 100 && depth >= 0 && depth <= {top} decreases depth calls 16 else 0 {{ if depth <= 0 {{ return n; }} let pair = [n, depth]; if pair.len() > 2 {{ return 0; }} down(n, depth - 1) }} probe p(a: Str max 64) -> Int {{ down(a.len(), {entry}) }}");
        measure(&wye_types::check_source(&text).unwrap()).unwrap().bytes
    };
    // 一层：pair 这个变量 2 × 8，写出来的那个式子 2 × 8。深度 0 到 8 是 9 层。
    assert_eq!(bytes(8, 8), 9 * 32);
    // 照契约里写的范围算，不照这一次给的深度。
    assert_eq!(bytes(8, 2), 9 * 32);
    assert_eq!(bytes(64, 64), 65 * 32);
    assert_eq!(bytes(1, 1), 2 * 32);
}

/// 把缓冲区借给函数（S26）。价钱：`&mut xs` 是一个节点，1 步；别的和普通的调用一样。
///
/// 收缓冲区的函数单独核对一次：进来的时候只知道里面有 0 到最多几个。调用回来，调用的一方只知道它没有变短——
/// “至少有几个”那一类的关系接着算数，“最多有几个”的作废。
#[test]
fn a_lent_buffer_comes_back_no_shorter() {
    let probe = |fns: &str, body: &str| {
        // 参数一定要用到；用不着它的那几条不比步数。
        let used = if body.contains("line") { "" } else { "let _ = line;" };
        let text = format!("{fns} probe t(line: Str max 64) -> Int {{ {used} {body} }}");
        let mut core = wye_types::check_source(&text).unwrap_or_else(|d| panic!("{text}\n前两层就没过：{}", d.msg));
        wye_perms::check(&core).unwrap_or_else(|d| panic!("{text}\n权限没过：{}", d.msg));
        wye_bounds::prove(&mut core)?;
        Ok::<_, Diag>((measure(&core)?, core))
    };
    const XS: &str = "let mut xs: [Int; max 4] = [];";
    const ADD: &str = "fn add(xs: &mut [Int; max 4], n: Int) -> Bool { if xs.len() >= 4 { return false; } xs.push(n); true }";
    const FULL: &str = "往缓冲区 `xs` 里加的时候，看不出它还没满：它最多放 4 个";
    const BEYOND: &str = "下标可能超出缓冲区 `xs` 现在的长度：取的只能是已经放进去的成员";
    let ok = |body: &str| probe(ADD, body).unwrap_or_else(|d| panic!("{body}\n{}", d.msg)).0;
    let no = |body: &str| match probe(ADD, body) {
        Ok((m, _)) => panic!("{body}\n应该被拒，却算出了 {} 步", m.steps),
        Err(d) => d.msg,
    };

    // 函数体走一遍：头一句 语句 1、if 1、比较 1、问长度 2、4 是 1、那一支 语句 1、return 1、false 1，9 步；push(n) 2 步；true 1 步。12 步。
    // 探针：声明 3；if 1、&& 1；头一次调用 1、&mut xs 1、line.len() 2、函数体 12；第二次 1、1、1、12；贵的那一支 2。
    // 内存只算主人那里的一份：4 × 8。
    assert_eq!(ok(&format!("{XS} if add(&mut xs, line.len()) && add(&mut xs, 7) {{ xs.len() }} else {{ 0 }}")), Measured { steps: 3 + 2 + 16 + 15 + 2, bytes: 32 });

    // 借出去以前知道“至少有一个”，回来还是。以前记下的长度，回来以后不会比现在的大。
    ok(&format!("{XS} xs.push(1); if add(&mut xs, 2) {{ xs[0] }} else {{ 0 }}"));
    ok(&format!("{XS} xs.push(1); xs.push(2); let n = xs.len(); let _ = add(&mut xs, 2); if n > 0 {{ xs[n - 1] = 7; }} 0"));
    // 刚好有几个就说不准了：加了一个还是没加，不知道。
    assert_eq!(no(&format!("{XS} if add(&mut xs, 2) {{ xs[0] }} else {{ 0 }}")), BEYOND);
    // 借出去以前知道“还没满”，回来就不知道了；再问一遍才行。
    assert_eq!(no(&format!("{XS} let _ = add(&mut xs, 1); xs.push(2); 0")), FULL);
    assert_eq!(no(&format!("{XS} if xs.len() < 3 {{ let _ = add(&mut xs, 1); xs.push(2); }} 0")), FULL);
    ok(&format!("{XS} let _ = add(&mut xs, 1); if xs.len() < 4 {{ xs.push(2); }} 0"));
    // 条件里借出去的也一样：`&&` 左边说的，右边调用完就作废。
    assert_eq!(no(&format!("{XS} if xs.len() < 4 && add(&mut xs, 1) {{ xs.push(2); }} 0")), FULL);
    // 只在一支里借出去，出了分岔照样作废。排在它后面的那几支里也作废（和给变量赋值一样，从严）；排在前面的不受影响。
    assert_eq!(no(&format!("{XS} if line.is_empty() {{ let _ = add(&mut xs, 1); }} xs.push(2); 0")), FULL);
    assert_eq!(no(&format!("{XS} if line.is_empty() {{ let _ = add(&mut xs, 1); }} else {{ xs.push(2); }} 0")), FULL);
    ok(&format!("{XS} if line.is_empty() {{ xs.push(2); }} else {{ let _ = add(&mut xs, 1); }} 0"));
    // 在别的式子里面借出去：加进去的那个值里、下标里、match 的条件里。
    assert_eq!(no(&format!("{XS} xs.push(1); xs.push(2); xs.push(3); xs.push(if add(&mut xs, 1) {{ 1 }} else {{ 2 }}); 0")), FULL);
    ok(&format!("{XS} xs.push(1); xs[if add(&mut xs, 1) {{ 0 }} else {{ 0 }}]").replace("xs[if add(&mut xs, 1) { 0 } else { 0 }]", "let k = if add(&mut xs, 1) { 0 } else { 0 }; xs[0] = k; 0"));
    assert_eq!(no(&format!("{XS} match line.len() {{ n if n > 3 && add(&mut xs, n) => {{ return 1; }} _ => {{ xs.push(2); }} }} 0")), FULL);

    // 循环：借出去的那一句，一圈让长度多 0 到 4 个。“至少有一个”带得过循环，“最多有几个”带不过去。
    ok(&format!("{XS} xs.push(1); for i in 0..9 {{ let _ = add(&mut xs, i); xs[0] = i; }} xs[0]"));
    assert_eq!(no(&format!("{XS} for i in 0..3 {{ let _ = add(&mut xs, i); xs.push(i); }} 0")), FULL);
    ok(&format!("{XS} for i in 0..3 {{ xs.push(i); }} let _ = add(&mut xs, 1); 0"));
    assert_eq!(no(&format!("{XS} for i in 0..3 {{ xs.push(i); if i > 1 {{ let _ = add(&mut xs, i); }} }} 0")), FULL);

    // 函数那一侧：进来的时候什么都不知道，加之前、取之前都要先看。
    let alone = |body: &str| probe(&format!("fn f(xs: &mut [Int; max 4]) -> Int {{ {body} }}"), &format!("{XS} f(&mut xs)")).map(|_| ()).map_err(|d| d.msg);
    assert_eq!(alone("xs.push(1); 0"), Err(FULL.into()));
    assert_eq!(alone("xs[0]"), Err(BEYOND.into()));
    assert_eq!(alone("if xs.len() > 0 { xs[0] = 3; } if xs.len() < 4 { xs.push(1); } xs.len()"), Ok(()));
    // 再借给别的函数，也是只会变长。
    let relay = format!("{ADD} fn relay(xs: &mut [Int; max 4], n: Int) -> Int {{ if xs.len() < 1 {{ return 0; }} let _ = add(&mut xs, n); xs[0] }}");
    probe(&relay, &format!("{XS} xs.push(1); relay(&mut xs, 2)")).unwrap();

    // 结果和参数的关系，说的是调用**以前**的长度：回来以后长度也许变了，不能当成说现在的。
    let echo = "fn echo(xs: &mut [Int; max 4], k: Int) -> Int requires k >= 0 && k <= 4 ensures result >= k && result <= k { if xs.len() < 4 { xs.push(k); } k }";
    let d = probe(echo, &format!("{XS} let n = echo(&mut xs, xs.len()); if n < 4 {{ xs.push(1); }} 0")).unwrap_err();
    assert_eq!(d.msg, FULL);
    // 先记在变量里的，关系照旧：n 就是 k，k 不比现在的长度大。
    probe(echo, &format!("{XS} xs.push(5); let k = xs.len(); let n = echo(&mut xs, k); if n > 0 {{ xs[n - 1] }} else {{ 0 }}")).unwrap();
    // 对参数的要求是在函数跑之前看的：这时候的长度就是给的那个。
    let set = "fn set(xs: &mut [Int; max 4], i: Int, n: Int) -> Bool requires i >= 0 && i < n { if i < xs.len() { xs[i] = n; } true }";
    probe(set, &format!("{XS} xs.push(5); if set(&mut xs, 0, xs.len()) {{ 1 }} else {{ 0 }}")).unwrap();
    // 算后面的参数时缓冲区又变过的不行：前面那个长度是变长以前算的，拿现在的长度说它不作数。
    let nested = "fn one(xs: &mut [Int; max 4]) -> Int { if xs.len() < 4 { xs.push(1); } 4 } fn under(a: Int, b: Int, c: Int) -> Int requires a < b { if a > 0 || b > 0 { c } else { 0 } }";
    probe(nested, &format!("{XS} xs.push(5); let c = one(&mut xs); under(0, xs.len(), c)")).unwrap();
    let d = probe(nested, &format!("{XS} xs.push(5); under(0, xs.len(), one(&mut xs))")).unwrap_err();
    assert!(d.msg.contains("under"), "{}", d.msg);

    // 缓冲区里放着的文字是别处放进去的：函数里照整个程序最长的那一段算，不照函数自己看得见的。
    // `s == "x"` 扫两段文字：最长 max 字节、和 1 字节。max 多 6,400 字节，正好多 100 步。
    let first = |max: u32| {
        let text = format!("fn first(xs: &mut [Str; max 2]) -> Int {{ if xs.len() < 1 {{ return 0; }} let s = xs[0]; if s == \"x\" {{ 1 }} else {{ 0 }} }} probe t(line: Str max {max}) -> Int {{ let mut xs: [Str; max 2] = []; xs.push(line); first(&mut xs) }}");
        let mut core = wye_types::check_source(&text).unwrap();
        wye_bounds::prove(&mut core).unwrap();
        measure(&core).unwrap().steps
    };
    assert_eq!(first(6_464) - first(64), 100);

    // 调用自己的函数借着同一个缓冲区一层层走进去：内存还是一份。
    let deep = "fn deep(xs: &mut [Int; max 4], depth: Int) -> Int requires depth >= 0 && depth <= 8 decreases depth calls 16 else 0 { if depth <= 0 { return 1; } if xs.len() < 4 { xs.push(depth); } deep(&mut xs, depth - 1) }";
    let (measured, _) = probe(deep, &format!("{XS} deep(&mut xs, 8)")).unwrap();
    // 函数体：头一句 语句 1、if 1、比较 3、那一支 3，8 步；第二句 语句 1、if 1、比较 1、长度 2、4 是 1、push 2，8 步；
    // 调用自己：调用 1、&mut xs 1、depth - 1 是 3、次数用完时的 0 是 1，6 步。22 步，16 遍。探针：补上的 `let _ = line;` 3、声明 3、调用 1、&mut 1、8 是 1。
    assert_eq!(measured, Measured { steps: 9 + 16 * 22, bytes: 32 });
}

/// 往外面给的缓冲区里写（S26）：进来总是空的，不算步数，内存照放满记；成员是 Byte 的，一个记一个字节，
/// 放进去的数看范围，取出来的数知道在 0 到 255 里。步数是对着价目表手算的。
#[test]
fn what_a_probe_hands_out_starts_empty_and_bytes_stay_bytes() {
    let probe = |outs: &str, body: &str| {
        let text = format!("probe t(line: Str max 300, {outs}) -> Int {{ {body} }}");
        let mut core = wye_types::check_source(&text).unwrap_or_else(|d| panic!("{text}\n前两层就没过：{}", d.msg));
        wye_perms::check(&core).unwrap_or_else(|d| panic!("{text}\n权限没过：{}", d.msg));
        wye_bounds::prove(&mut core)?;
        measure(&core)
    };
    const OUT: &str = "out: &mut [Byte; max 4]";
    let ok = |body: &str| probe(OUT, body).unwrap_or_else(|d| panic!("{body}\n{}", d.msg));
    let no = |body: &str| probe(OUT, body).map(|m| panic!("{body}\n应该被拒，却算出了 {} 步", m.steps)).unwrap_err().msg;

    // push(7) 2 步；let b = out[0]：语句 1、取 1、下标 1、模式 1；b + line.len()：加 1、变量 1、问长度 2。
    assert_eq!(ok("out.push(7); let b = out[0]; b + line.len()"), Measured { steps: 2 + 4 + 4, bytes: 4 });
    // 一百万个字节就是 1 MB；整数一个 8 个字节；几个一起加起来，自己声明的也加上（声明 3 步）。
    assert_eq!(probe("out: &mut [Byte; max 1M]", "out.push(7); line.len()"), Ok(Measured { steps: 2 + 2, bytes: 1 << 20 }));
    assert_eq!(probe("a: &mut [Byte; max 3], b: &mut [Int; max 2]", "let mut c: [Byte; max 9] = []; a.push(1); b.push(300); c.push(2); c.len() + line.len()"), Ok(Measured { steps: 3 + 2 + 2 + 2 + 5, bytes: 3 + 16 + 9 }));

    // 进来是空的：不看就加得下 4 个，第 5 个不行；没有加过的时候，不看就取不行。
    ok("out.push(1); out.push(2); out.push(3); out.push(4); line.len()");
    assert_eq!(no("out.push(1); out.push(2); out.push(3); out.push(4); out.push(5); line.len()"), "往缓冲区 `out` 里加的时候，看不出它还没满：它最多放 4 个");
    assert_eq!(no("out[0] + line.len()"), "下标可能超出缓冲区 `out` 现在的长度：取的只能是已经放进去的成员");

    // 取出来的在 0 到 255 里：乘大数不会溢出；拿来当 256 个成员的下标，还差一头（长度）要看。
    ok("out.push(7); let b = out[0]; if b * 36170086419038336 > 0 { 1 } else { line.len() }");
    assert_eq!(no("out.push(7); let b = out[0]; if b * 36170086419038337 > 0 { 1 } else { line.len() }"), "这里可能算出超出 Int 范围的数");
    // 放进去的数只看范围：文字的一个字节、余数、按位与，都看得出来。长度可能到 300，看不出来，挡一下就行。
    ok("if line.len() > 0 { out.push(line[0]); } 0");
    ok("let n = line.len(); out.push(b'0' + n % 10); out.push(n & 255); out[0] = n & 0x7f; 0");
    let said = no("out.push(line.len()); 0");
    assert_eq!(said, "缓冲区 `out` 的成员是 Byte，放进去的数要在 0 到 255 里：这里可能是 0 到 300");
    ok("let n = line.len(); if n < 256 { out.push(n); } 0");
    assert_eq!(no("out.push(1); out[0] = 0 - 1; line.len()"), "缓冲区 `out` 的成员是 Byte，放进去的数要在 0 到 255 里：这里可能是 -1 到 -1");
    // 借给函数：回来以后只知道没有变短，取出来的照旧是一个字节。
    let lent = |body: &str| {
        let text = format!("fn add(to: &mut [Byte; max 4], b: Int) -> Bool requires b >= 0 && b <= 255 {{ if to.len() >= 4 {{ return false; }} to.push(b); true }} probe t(line: Str max 300, {OUT}) -> Int {{ {body} }}");
        let mut core = wye_types::check_source(&text).unwrap_or_else(|d| panic!("{text}\n{}", d.msg));
        wye_bounds::prove(&mut core).and_then(|()| measure(&core)).map(|_| ()).map_err(|d| d.msg)
    };
    assert_eq!(lent("out.push(1); if add(&mut out, 200) { out[0] * 36170086419038336 } else { line.len() }"), Ok(()));
    assert!(lent("if add(&mut out, line.len()) { 1 } else { 0 }").unwrap_err().contains("`add`"));
}
