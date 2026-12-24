//! 权限这一层的规则。

use wye_core::ir::Contract;
use wye_perms::{check_source, Card, Kind, Policy};
use wye_syntax::Diag;

fn source(contract: &str, body: &str) -> String {
    format!("check t() -> Finding {contract} {{ {body} }}")
}

fn card(contract: &str, body: &str) -> Card {
    let text = source(contract, body);
    check_source(&text, None).unwrap_or_else(|d| panic!("{text}\n{} / {:?}", d.msg, d.hint)).1
}

fn err(contract: &str, body: &str) -> Diag {
    let text = source(contract, body);
    check_source(&text, None).map(|_| ()).expect_err(&text)
}

const PASS: &str = "Finding::pass()";

#[test]
fn a_program_that_touches_nothing_needs_no_contract() {
    let c = card("", PASS);
    assert!(c.grants().is_empty() && c.limits().is_empty());
    assert_eq!(c.line(), "什么都不碰；1 种结论；没有声明上限");
    assert!(c.text().contains("什么都不碰，只做计算") && c.text().contains("没有声明\n"));
    // 只做计算的函数不要权限。
    let c = card("", "let n = \" 42 \".trim().parse_int(); match n { Some(42) => Finding::hit(\"是\"), _ => Finding::pass() }");
    assert_eq!(c.outcomes().len(), 2);
}

#[test]
fn what_the_program_uses_and_what_the_contract_says_are_the_same() {
    // 能读内容就能看属性：读过的文件，再看它在不在，不用另写 stats。
    let c = card("reads \"/etc/passwd\"", "if !fs::exists(\"/etc/passwd\") { return Finding::pass(); } let Ok(t) = fs::read(\"/etc/passwd\", max: 1K) else { return Finding::skipped(\"读不了\"); }; if t.is_empty() { Finding::hit(\"空的\") } else { Finding::pass() }");
    assert_eq!(c.grants(), ["读内容：/etc/passwd"]);
    // 同一个文件可以用好几次。
    let c = card("stats \"/etc/shadow\"", "if fs::exists(\"/etc/shadow\") { match fs::mode(\"/etc/shadow\") { Ok(0) => Finding::hit(\"零\"), _ => Finding::pass() } } else { Finding::pass() }");
    assert_eq!(c.grants(), ["看属性：/etc/shadow"]);
    // 契约的顺序随便写，卡片上的顺序是固定的：读、看、端口、进程。
    let c = card(
        "sees procs, ports stats \"/etc/b\" reads \"/etc/a\"",
        "if fs::exists(\"/etc/b\") { return Finding::pass(); } for l in host::listeners() { for p in host::procs() { if l.process == p.name { return Finding::hit(\"有\"); } } } match fs::read(\"/etc/a\", max: 1K) { Ok(_) => Finding::pass(), Err(_) => Finding::skipped(\"读不了\") }",
    );
    assert_eq!(c.grants(), ["读内容：/etc/a", "看属性：/etc/b", "看监听端口表", "看进程表"]);
    assert!(c.line().starts_with("读 /etc/a；看属性 /etc/b；看监听端口表；看进程表；3 种结论"), "{}", c.line());
    // 预算和 total 照着念出来，并且写明还没有核对。
    let c = card("budget bytes 3000, steps 7 total", PASS);
    assert_eq!(c.limits(), ["最多 7 步", "最多占用 3,000 字节 内存", "一定终止"]);
    assert!(c.text().contains("声明的上限（还没有核对）"));
}

/// 程序里每一个能写表达式的位置，都在这一层的眼皮底下：往任何一个位置塞一次没声明的调用，都会被拦住。
#[test]
fn no_corner_of_the_program_escapes() {
    let sneak = "fs::exists(\"/etc/shadow\")";
    let corners = [
        "if X { } Finding::pass()",
        "let a = X; if a { } Finding::pass()",
        "let a = !X; if a { } Finding::pass()",
        "let a = (1, X); let (_, b) = a; if b { } Finding::pass()",
        "let a = Some(X); match a { Some(true) => Finding::hit(\"有\"), _ => Finding::pass() }",
        "let a = { let b = X; b }; if a { } Finding::pass()",
        "let mut a = false; a = X; if a { } Finding::pass()",
        "if true && X { } Finding::pass()",
        "if false || (1 > 2) == X { } Finding::pass()",
        "if true { } else if X { } Finding::pass()",
        "if true { if X { } } Finding::pass()",
        "if true { } else { if X { } } Finding::pass()",
        "match X { true => Finding::hit(\"有\"), false => Finding::pass() }",
        "match 1 { n if n > 0 && X => Finding::hit(\"有\"), _ => Finding::pass() }",
        "match 1 { 1 => if X { Finding::hit(\"有\") } else { Finding::pass() }, _ => Finding::pass() }",
        "let Some(a) = \"1\".parse_int() else { if X { } return Finding::pass(); }; if a > 0 { } Finding::pass()",
        "let Some(a) = (if X { Some(1) } else { None }) else { return Finding::pass(); }; if a > 0 { } Finding::pass()",
        "for _ in 0..(if X { 1 } else { 2 }) { } Finding::pass()",
        "for _ in (if X { 1 } else { 2 })..3 { } Finding::pass()",
        "for _ in \"a\".split(if X { \":\" } else { \",\" }) { } Finding::pass()",
        "for _ in 0..3 { if X { break; } } Finding::pass()",
        "for _ in 0..3 { for _ in 0..3 { if X { continue; } } } Finding::pass()",
        "if \"a\".contains(if X { \"a\" } else { \"b\" }) { } Finding::pass()",
        "if (if X { \"a\" } else { \"b\" }).is_empty() { } Finding::pass()",
        "match \"a:b\".split(\":\").nth(if X { 0 } else { 1 }) { Some(_) => Finding::hit(\"有\"), None => Finding::pass() }",
        "return if X { Finding::hit(\"有\") } else { Finding::pass() };",
        "if X { Finding::hit(\"有\") } else { Finding::pass() }",
        "{ { { if X { } } } } Finding::pass()",
        "let a = [true, X]; for b in a { if b { } } Finding::pass()",
        "for b in [X] { if b { } } Finding::pass()",
        "let a = [1, 2]; if a[if X { 0 } else { 1 }] > 0 { } Finding::pass()",
        "let Some(a) = \"a:b\".split(if X { \":\" } else { \",\" }).collect(max: 4) else { return Finding::pass(); }; if a.len() > 0 { } Finding::pass()",
    ];
    assert_eq!(corners.len(), 32);
    for corner in corners {
        // 没塞东西时，这段程序本身是通得过的：下面被拒，只能是因为塞进去的那一次调用。
        let plain = source("", &corner.replace('X', "true"));
        if let Err(d) = check_source(&plain, None) {
            panic!("{plain}: {} / {:?}", d.msg, d.hint);
        }
        let text = source("", &corner.replace('X', sneak));
        match check_source(&text, None) {
            Err(d) if d.msg.contains("契约里没有声明看 \"/etc/shadow\"") => {
                // 报错指着的就是塞进去的那个路径。
                assert_eq!(&text[d.span.start as usize..d.span.end as usize], "\"/etc/shadow\"", "{corner}");
            }
            other => panic!("{corner}: {:?}", other.map(|_| ()).map_err(|d| d.msg)),
        }
        // 老老实实声明了，就又能过。
        let declared = source("stats \"/etc/shadow\"", &corner.replace('X', sneak));
        assert!(check_source(&declared, None).is_ok(), "{declared}");
    }
}

#[test]
fn a_check_says_only_what_is_written_in_it() {
    // 同一句话写几次都算一种；命中排在前面，查不了其次，没有问题最后。
    let c = card(
        "stats \"/etc/a\"",
        "if fs::exists(\"/etc/a\") { return Finding::pass(); } match fs::mode(\"/etc/a\") { Ok(0) => Finding::skipped(\"看不了\"), Ok(1) => Finding::hit(\"一\"), Ok(2) => Finding::hit(\"二\"), Ok(3) => Finding::hit(\"一\"), Ok(_) => Finding::pass(), Err(_) => Finding::skipped(\"看不了\") }",
    );
    let got: Vec<(Kind, &str)> = c.outcomes().iter().map(|o| (o.kind, o.message.as_str())).collect();
    assert_eq!(got, [(Kind::Hit, "一"), (Kind::Hit, "二"), (Kind::Skipped, "看不了"), (Kind::Pass, "")]);
    // 同一句话，“命中”和“查不了”是两种结论。
    let c = card("", "if 1 > 2 { Finding::hit(\"同一句\") } else { Finding::skipped(\"同一句\") }");
    assert_eq!(c.outcomes().len(), 2);
    // 正好 8 种可以，第 9 种不行；重复的不占名额。
    let arms = |n: usize| (1..=n).map(|i| format!("{i} => Finding::hit(\"第 {i} 种\"), {i}00 => Finding::hit(\"第 {i} 种\"),")).collect::<String>();
    assert_eq!(card("", &format!("match 5 {{ {} _ => Finding::hit(\"第 1 种\") }}", arms(8))).outcomes().len(), 8);
    assert!(err("", &format!("match 5 {{ {} _ => Finding::pass() }}", arms(8))).msg.contains("超过了 8 种"));
    // 说明里可以写标点、路径、数字；卡片上原样显示。
    let c = card("", "Finding::hit(\"/etc/shadow 的权限是 0644（应该是 0600）；\\\"引号\\\" 也行\")");
    assert!(c.text().contains("命中：/etc/shadow 的权限是 0644（应该是 0600）；\"引号\" 也行\n"));
}

#[test]
fn a_policy_only_looks_at_the_contract() {
    let policy = Policy { name: "测试".into(), reads: vec!["/etc/ssh/".into(), "/etc/passwd".into()], stats: vec!["/boot/".into()], ports: true, procs: false, max_steps: Some(1000), max_bytes: None };
    let judge = |contract: &str, body: &str| check_source(&source(contract, body), Some(&policy)).map(|_| ()).map_err(|d| d.msg);
    let read = |path: &str| format!("match fs::read(\"{path}\", max: 1K) {{ Ok(_) => Finding::pass(), Err(_) => Finding::skipped(\"读不了\") }}");
    let look = |path: &str| format!("if fs::exists(\"{path}\") {{ Finding::hit(\"有\") }} else {{ Finding::pass() }}");
    assert_eq!(judge("reads \"/etc/ssh/sshd_config\"", &read("/etc/ssh/sshd_config")), Ok(()));
    assert_eq!(judge("reads \"/etc/passwd\"", &read("/etc/passwd")), Ok(()));
    assert_eq!(judge("stats \"/boot/grub/grub.cfg\"", &look("/boot/grub/grub.cfg")), Ok(()));
    // 能读的范围里，当然也能只看属性。
    assert_eq!(judge("stats \"/etc/ssh/sshd_config\"", &look("/etc/ssh/sshd_config")), Ok(()));
    assert_eq!(judge("budget steps 1000, bytes 99G", PASS), Ok(()));
    assert_eq!(judge("", PASS), Ok(()));
    for (contract, body, why) in [
        ("reads \"/etc/passwd-\"", read("/etc/passwd-"), "测试的政策不允许读 \"/etc/passwd-\""),
        ("reads \"/etc/shadow\"", read("/etc/shadow"), "不允许读"),
        ("reads \"/boot/grub/grub.cfg\"", read("/boot/grub/grub.cfg"), "不允许读"),
        ("stats \"/etc/shadow\"", look("/etc/shadow"), "不允许看 \"/etc/shadow\""),
        ("sees procs", "for p in host::procs() { if p.pid == 1 { return Finding::hit(\"有\"); } } Finding::pass()".to_string(), "不允许看进程表"),
        ("budget steps 1001", PASS.to_string(), "最多允许 1000 步"),
    ] {
        assert!(judge(contract, &body).unwrap_err().contains(why), "{contract}");
    }
    assert_eq!(judge("sees ports", "for l in host::listeners() { if l.port == 1 { return Finding::hit(\"有\"); } } Finding::pass()"), Ok(()));
    // 什么都没写的政策什么都不允许；但什么都不碰的检查照样能过。
    let nothing = Policy::default();
    assert!(nothing.check(&Contract::default()).is_ok());
    let d = check_source(&source("stats \"/etc/a\"", &look("/etc/a")), Some(&nothing)).unwrap_err();
    assert!(d.msg.contains("这份政策不允许看") && d.hint.unwrap().contains("不允许看任何文件"));
}
