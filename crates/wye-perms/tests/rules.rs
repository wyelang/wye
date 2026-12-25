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
    let policy = Policy { name: "测试".into(), reads: vec!["/etc/ssh/".into(), "/etc/passwd".into()], stats: vec!["/boot/".into()], demotes: Vec::new(), tightens: vec!["/opt/app/".into()], ports: true, procs: false, max_steps: Some(1000), max_bytes: None };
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

fn fix_source(contract: &str, body: &str) -> String {
    format!("fix t() -> Outcome {contract} {{ {body} }}")
}

/// 动手以后的三种情况，各给各的结论。
const ARMS: &str = "{ Ok(Some(change)) => Outcome::done(change, \"改了\"), Ok(None) => Outcome::nothing(\"不用改\"), Err(_) => Outcome::failed(\"改不了\") }";

/// 动一次手，三种结论。
fn tighten(path: &str) -> String {
    format!("match fs::tighten(\"{path}\") {ARMS}")
}

fn demote(path: &str) -> String {
    format!("match fs::demote(\"{path}\") {ARMS}")
}

/// 两个文件各动一次：第二个改不了，第一个改回去。`first`、`second` 是两处调用的写法。
fn two(first: &str, second: &str) -> String {
    format!(
        "let Ok(x) = {first} else {{ return Outcome::failed(\"f\"); }}; match {second} {{ Ok(Some(y)) => match x {{ Some(x) => Outcome::done(x.with(y), \"都改了\"), None => Outcome::done(y, \"改了后一个\") }}, Ok(None) => match x {{ Some(x) => Outcome::done(x, \"改了前一个\"), None => Outcome::nothing(\"n\") }}, Err(_) => match x {{ Some(x) => Outcome::reverted(x, \"改回去了\"), None => Outcome::failed(\"g\") }} }}"
    )
}

/// 修复（S15、S18）：会改什么写在契约里，不多不少；每个动作只写一处，不在循环里，不在函数里。
#[test]
fn a_fix_changes_what_its_contract_says_once_each() {
    let card = |contract: &str, body: &str| {
        let text = fix_source(contract, body);
        check_source(&text, None).unwrap_or_else(|d| panic!("{text}\n{} / {:?}", d.msg, d.hint)).1
    };
    let e = |contract: &str, body: &str| {
        let text = fix_source(contract, body);
        let d = check_source(&text, None).map(|_| ()).expect_err(&text);
        format!("{} {}", d.msg, d.hint.unwrap_or_default())
    };
    let c = card("tightens \"/etc/a\"", &tighten("/etc/a"));
    assert!(c.is_fix());
    assert_eq!(c.acts(), ["去掉“其他用户可写”：/etc/a"]);
    assert!(c.grants().is_empty());
    // 改了排最前面，然后是不用改，最后是没改成。
    assert_eq!(c.outcomes().iter().map(|o| (o.kind, o.message.as_str())).collect::<Vec<_>>(), [(Kind::Done, "改了"), (Kind::Nothing, "不用改"), (Kind::Failed, "改不了")]);
    assert_eq!(c.line(), "修复；会去掉 /etc/a 的“其他用户可写”；3 种结论；没有声明上限");
    // 第二种动作：去掉 SUID、SGID 位。各声明各的，卡片上各说各的。
    let c = card("demotes \"/usr/bin/a\"", &demote("/usr/bin/a"));
    assert_eq!(c.acts(), ["去掉 SUID、SGID 位：/usr/bin/a"]);
    assert_eq!(c.line(), "修复；会去掉 /usr/bin/a 的 SUID、SGID 位；3 种结论；没有声明上限");
    assert!(e("tightens \"/usr/bin/a\"", &demote("/usr/bin/a")).contains("契约里没有声明会去掉 SUID、SGID 位 \"/usr/bin/a\""));
    assert!(e("demotes \"/usr/bin/a\"", &tighten("/usr/bin/a")).contains("契约里没有声明会改 \"/usr/bin/a\""));
    // 同一个文件可以既看又改；看和改各声明各的。
    let look = format!("if !fs::exists(\"/etc/a\") {{ return Outcome::nothing(\"没有\"); }} {}", tighten("/etc/a"));
    let c = card("stats \"/etc/a\" tightens \"/etc/a\"", &look);
    assert_eq!((c.acts().len(), c.grants()), (1, vec!["看属性：/etc/a".to_string()]));
    assert!(e("tightens \"/etc/a\"", &look).contains("契约里没有声明看 \"/etc/a\""));
    assert!(e("stats \"/etc/a\"", &look).contains("修复的契约里没有写要改什么"));
    // 声明了能看，不等于声明了能改；反过来也一样。
    assert!(e("stats \"/etc/b\" tightens \"/etc/a\"", &format!("if fs::exists(\"/etc/b\") {{ return Outcome::nothing(\"n\"); }} {}", tighten("/etc/b"))).contains("契约里没有声明会改 \"/etc/b\""));
    assert!(e("reads \"/etc/b\" tightens \"/etc/a\" budget bytes 1K", &format!("match fs::read(\"/etc/b\", max: 1K) {{ _ => {{}} }} {}", tighten("/etc/b"))).contains("在契约里加上 tightens \"/etc/b\""));
    assert!(e("stats \"/usr/bin/a\" tightens \"/etc/a\"", &format!("if fs::exists(\"/usr/bin/a\") {{ return Outcome::nothing(\"n\"); }} {}", demote("/usr/bin/a"))).contains("在契约里加上 demotes \"/usr/bin/a\""));
    // 用到的必须声明，声明了的必须用到。
    assert!(e("tightens \"/etc/a\"", &tighten("/etc/b")).contains("契约里没有声明会改 \"/etc/b\""));
    assert!(e("tightens \"/etc/a\", \"/etc/b\"", &tighten("/etc/a")).contains("契约声明了会改 \"/etc/b\"，程序却没有改它"));
    assert!(e("tightens \"/etc/a\" demotes \"/usr/bin/a\"", &tighten("/etc/a")).contains("契约声明了会去掉 \"/usr/bin/a\" 的 SUID、SGID 位，程序却没有"));
    assert!(e("", "Outcome::nothing(\"n\")").contains("修复的契约里没有写要改什么"));
    // 每个动作只写一处：两处一先一后、分在两支里，都不行。
    assert!(e("tightens \"/etc/a\"", &two("fs::tighten(\"/etc/a\")", "fs::tighten(\"/etc/a\")")).contains("\"/etc/a\" 在前面已经有一处 fs::tighten 了"));
    assert!(e("demotes \"/usr/bin/a\"", &two("fs::demote(\"/usr/bin/a\")", "fs::demote(\"/usr/bin/a\")")).contains("\"/usr/bin/a\" 在前面已经有一处 fs::demote 了"));
    let branches = format!("if fs::exists(\"/etc/b\") {{ {} }} else {{ {} }}", tighten("/etc/a"), tighten("/etc/a"));
    assert!(e("stats \"/etc/b\" tightens \"/etc/a\"", &branches).contains("同一个文件的同一个动作只写一处"));
    // 两个文件各一处：可以。两种动作各一处：也可以，卡片上先说收紧权限的、再说去掉特殊位的。
    let c = card("tightens \"/etc/a\", \"/etc/b\"", &two("fs::tighten(\"/etc/a\")", "fs::tighten(\"/etc/b\")"));
    assert_eq!(c.acts().len(), 2);
    assert_eq!(c.outcomes().iter().map(|o| (o.kind, o.message.as_str())).collect::<Vec<_>>(), [(Kind::Done, "都改了"), (Kind::Done, "改了后一个"), (Kind::Done, "改了前一个"), (Kind::Nothing, "n"), (Kind::Failed, "f"), (Kind::Failed, "g"), (Kind::Reverted, "改回去了")]);
    let c = card("demotes \"/usr/bin/a\" tightens \"/etc/a\"", &two("fs::demote(\"/usr/bin/a\")", "fs::tighten(\"/etc/a\")"));
    assert_eq!(c.acts(), ["去掉“其他用户可写”：/etc/a", "去掉 SUID、SGID 位：/usr/bin/a"]);
    assert_eq!(c.line(), "修复；会去掉 /etc/a 的“其他用户可写”；会去掉 /usr/bin/a 的 SUID、SGID 位；7 种结论；没有声明上限");
    // 同一个文件只做一种动作。
    assert!(e("tightens \"/usr/bin/a\" demotes \"/usr/bin/a\"", &two("fs::tighten(\"/usr/bin/a\")", "fs::demote(\"/usr/bin/a\")")).contains("\"/usr/bin/a\" 已经写在 tightens 里了"));
    assert!(e("demotes \"/usr/bin/a\" tightens \"/usr/bin/a\"", &two("fs::tighten(\"/usr/bin/a\")", "fs::demote(\"/usr/bin/a\")")).contains("\"/usr/bin/a\" 已经写在 demotes 里了"));
    // 不在循环里：转多少圈，就是做多少次。`for` 后面那一串不算在圈里。
    let in_loop = |call: &str| format!("for _ in 0..1 {{ match {call} {{ Ok(Some(c)) => return Outcome::done(c, \"d\"), Ok(None) => return Outcome::nothing(\"m\"), Err(_) => return Outcome::failed(\"f\") }} }} Outcome::nothing(\"n\")");
    let deep = "for _ in 0..2 { if true { for _ in 0..2 { } } else { match fs::tighten(\"/etc/a\") { Ok(Some(c)) => return Outcome::done(c, \"d\"), Ok(None) => {} Err(_) => {} } } } Outcome::nothing(\"n\")";
    for looped in [in_loop("fs::tighten(\"/etc/a\")"), deep.to_string()] {
        assert!(e("tightens \"/etc/a\"", &looped).contains("动作不能写在循环里"), "{looped}");
    }
    assert!(e("demotes \"/usr/bin/a\"", &in_loop("fs::demote(\"/usr/bin/a\")")).contains("动作不能写在循环里"));
    // 不在函数里：函数里拿到的是回执，类型那一层先拦住了（权限这一层原来的那一条还在，几丁也各有一份）。
    let text = format!("fn quiet(line: Str) -> Bool {{ match fs::tighten(\"/etc/a\") {{ Ok(None) => true, Ok(Some(c)) => false, Err(_) => line.is_empty() }} }} {}", fix_source("tightens \"/etc/a\"", "if quiet(\"x\") { Outcome::nothing(\"d\") } else { Outcome::nothing(\"n\") }"));
    assert!(check_source(&text, None).map(|_| ()).unwrap_err().msg.contains("函数里不能有回执"));
    // 路径的规矩和看的时候一样：写全、直接写、一个文件。
    for (path, why) in [("/etc/../a", "路径里不能有 `..`"), ("/etc/cron.d/", "不能以 / 结尾"), ("/etc/*", "不能用通配符"), ("etc/a", "要从 / 开始写全")] {
        assert!(e(&format!("tightens \"{path}\""), &tighten(path)).contains(why), "{path}");
        assert!(e(&format!("demotes \"{path}\""), &demote(path)).contains(why), "{path}");
    }
    assert!(e("tightens \"/etc/a\"", &format!("let p = \"/etc/a\"; match fs::tighten(p) {ARMS}")).contains("路径只能直接写成字符串，这里是变量 `p`"));
    assert!(e("demotes \"/etc/a\"", &format!("let p = \"/etc/a\"; match fs::demote(p) {ARMS}")).contains("路径只能直接写成字符串，这里是变量 `p`"));
    // 结论的规矩也一样：说明直接写（四种结论都是），最多 8 种。
    let read = "let Ok(t) = fs::read(\"/etc/b\", max: 1K) else { return Outcome::failed(\"f\"); };";
    for said in ["Ok(Some(c)) => Outcome::done(c, t), Ok(None) => Outcome::nothing(\"n\")", "Ok(Some(c)) => Outcome::reverted(c, t), Ok(None) => Outcome::nothing(\"n\")", "Ok(Some(c)) => Outcome::done(c, \"d\"), Ok(None) => Outcome::nothing(t)", "Ok(Some(c)) => Outcome::done(c, \"d\"), Ok(None) => Outcome::failed(t)"] {
        assert!(e("reads \"/etc/b\" tightens \"/etc/a\" budget bytes 1K", &format!("{read} match fs::tighten(\"/etc/a\") {{ {said}, Err(_) => Outcome::failed(\"g\") }}")).contains("结论的说明只能直接写成字符串"), "{said}");
    }
    let many: String = (1..=6).map(|i| format!("if m == {i} {{ return Outcome::nothing(\"第 {i} 种\"); }} ")).collect();
    assert!(e("stats \"/etc/a\" tightens \"/etc/a\"", &format!("let Ok(m) = fs::mode(\"/etc/a\") else {{ return Outcome::failed(\"f\"); }}; {many}{}", tighten("/etc/a"))).contains("这项修复能给出的结论超过了 8 种"));
    // 路径一共最多 8 个，看的和改的合起来算，两种动作也合起来算。
    let paths: Vec<String> = (0..5).map(|i| format!("\"/etc/{i}\"")).collect();
    assert!(e(&format!("stats {} tightens {}", paths.join(", "), paths[..4].join(", ")), "Outcome::nothing(\"n\")").contains("契约里的路径太多：有 9 个，最多 8 个"));
    assert!(e(&format!("stats {} tightens {} demotes \"/usr/bin/a\", \"/usr/bin/b\"", paths.join(", "), paths[..2].join(", ")), "Outcome::nothing(\"n\")").contains("契约里的路径太多：有 9 个，最多 8 个"));
}

/// 政策里“能改的范围”单独一行；能读、能看的范围不算数。
#[test]
fn a_policy_says_what_may_be_changed() {
    let policy = Policy::parse("name 测试\nreads /etc/ /var/log/\nstats /boot/\ntightens /etc/cron.d/ /etc/crontab\nsteps 1000\n").unwrap();
    assert_eq!(policy.tightens, ["/etc/cron.d/", "/etc/crontab"]);
    let judge = |contract: &str, body: &str| check_source(&fix_source(contract, body), Some(&policy)).map(|_| ()).map_err(|d| format!("{} {}", d.msg, d.hint.unwrap_or_default()));
    let one = |path: &str| judge(&format!("tightens \"{path}\""), &tighten(path));
    assert_eq!(one("/etc/crontab"), Ok(()));
    assert_eq!(one("/etc/cron.d/backup"), Ok(()));
    for path in ["/etc/crontab.bak", "/etc/cron.daily/x", "/etc/passwd", "/var/log/auth.log", "/boot/grub/grub.cfg", "/etc/cron.d"] {
        let said = one(path).unwrap_err();
        assert!(said.contains(&format!("测试的政策不允许改 \"{path}\"")) && said.contains("允许改的范围：/etc/cron.d/、/etc/crontab"), "{said}");
    }
    // 看的部分照旧由 reads / stats 管。
    assert_eq!(judge("stats \"/etc/crontab\" tightens \"/etc/crontab\"", &format!("if !fs::exists(\"/etc/crontab\") {{ return Outcome::nothing(\"没有\"); }} {}", tighten("/etc/crontab"))), Ok(()));
    assert!(judge("stats \"/root/x\" tightens \"/etc/crontab\"", &format!("if !fs::exists(\"/root/x\") {{ return Outcome::nothing(\"没有\"); }} {}", tighten("/etc/crontab"))).unwrap_err().contains("不允许看 \"/root/x\""));
    assert!(judge("tightens \"/etc/crontab\" budget steps 1001", &tighten("/etc/crontab")).unwrap_err().contains("最多允许 1000 步"));
    // 没写这一行的政策，什么都不许改。
    let none = Policy::parse("reads /etc/\n").unwrap();
    let d = check_source(&fix_source("tightens \"/etc/crontab\"", &tighten("/etc/crontab")), Some(&none)).map(|_| ()).unwrap_err();
    assert!(d.msg.contains("这份政策不允许改 \"/etc/crontab\"") && d.hint.unwrap().contains("不允许改任何东西"));
    // 去掉 SUID、SGID 位的范围另写一行：能收紧权限的地方，不等于能去掉特殊位；反过来也一样。
    let su = Policy::parse("name 测试\ntightens /etc/\ndemotes /usr/local/bin/ /usr/bin/pkexec\nsteps 1000\n").unwrap();
    assert_eq!(su.demotes, ["/usr/local/bin/", "/usr/bin/pkexec"]);
    let judge = |contract: &str, body: &str| check_source(&fix_source(contract, body), Some(&su)).map(|_| ()).map_err(|d| format!("{} {}", d.msg, d.hint.unwrap_or_default()));
    assert_eq!(judge("demotes \"/usr/bin/pkexec\"", &demote("/usr/bin/pkexec")), Ok(()));
    assert_eq!(judge("demotes \"/usr/local/bin/tool\"", &demote("/usr/local/bin/tool")), Ok(()));
    for path in ["/usr/bin/sudo", "/etc/crontab", "/usr/bin/pkexec.bak"] {
        let said = judge(&format!("demotes \"{path}\""), &demote(path)).unwrap_err();
        assert!(said.contains(&format!("测试的政策不允许去掉 \"{path}\" 的 SUID、SGID 位")) && said.contains("允许去掉 SUID、SGID 位的范围：/usr/local/bin/、/usr/bin/pkexec"), "{said}");
    }
    assert!(judge("tightens \"/usr/bin/pkexec\"", &tighten("/usr/bin/pkexec")).unwrap_err().contains("不允许改 \"/usr/bin/pkexec\""));
    let d = check_source(&fix_source("demotes \"/usr/bin/pkexec\"", &demote("/usr/bin/pkexec")), Some(&policy)).map(|_| ()).unwrap_err();
    assert!(d.msg.contains("测试的政策不允许去掉 \"/usr/bin/pkexec\" 的 SUID、SGID 位") && d.hint.unwrap().contains("不允许去掉任何文件的 SUID、SGID 位"));
    // 政策里的范围也要写全。
    assert!(Policy::parse("demotes usr\n").is_err());
    assert!(Policy::parse("tightens /etc/../\n").is_err());
    assert!(Policy::parse("tightens etc\n").is_err());
}
