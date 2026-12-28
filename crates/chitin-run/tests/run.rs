//! 解释器做的事和标准库写的是不是一回事，以及它自己要守的那几条规矩。
//! 期望的步数是对着 `wye-core/src/cost.rs` 的价目表手算的，不要从输出里抄。

use std::cell::Cell;

use chitin::Admitted;
use chitin_run::system::Entry;
use chitin_run::{call, call_with, run_on_this_stack, Datum, Filled, Finding, FsFail, Listener, Proc, Sandbox, Stop, System};
use wye_core::ir::Limit;
use wye_core::pack;

/// 源文本走完整的一条路，预算正好给到最坏情况。
fn compile(contract: &str, body: &str) -> Admitted {
    let text = format!("check t() -> Finding {contract} budget steps 1 total {{ {body} }}");
    let mut program = wye_types::check_source(&text).unwrap_or_else(|d| panic!("{}：{text}", d.msg));
    wye_perms::check(&program).unwrap_or_else(|d| panic!("{}：{text}", d.msg));
    wye_bounds::prove(&mut program).unwrap();
    let worst = wye_bounds::measure_on_this_stack(&program).unwrap_or_else(|d| panic!("{}：{text}", d.msg));
    program.contract.steps = Some(Limit { value: worst.steps, at: Default::default() });
    program.contract.bytes = Some(Limit { value: worst.bytes, at: Default::default() });
    chitin::admit(&pack::encode(&program).unwrap()).unwrap()
}

/// 同上，前面带着几个函数。
fn compile_with(fns: &str, body: &str) -> Admitted {
    let text = format!("{fns} check t() -> Finding budget steps 1 total {{ {body} }}");
    let mut program = wye_types::check_source(&text).unwrap_or_else(|d| panic!("{}：{text}", d.msg));
    wye_perms::check(&program).unwrap_or_else(|d| panic!("{}：{text}", d.msg));
    wye_bounds::prove(&mut program).unwrap();
    let worst = wye_bounds::measure_on_this_stack(&program).unwrap_or_else(|d| panic!("{}：{text}", d.msg));
    program.contract.steps = Some(Limit { value: worst.steps, at: Default::default() });
    chitin::admit(&pack::encode(&program).unwrap()).unwrap()
}

fn with_file(content: &[u8]) -> Sandbox {
    let mut s = Sandbox::default();
    s.files.insert("/t".into(), (content.to_vec(), 0o644));
    s
}

/// `t` 是文件的内容；`cond` 是真是假。
fn holds(content: &[u8], cond: &str) -> bool {
    let body = format!("let Ok(t) = fs::read(\"/t\", max: 4096) else {{ return Finding::skipped(\"x\"); }}; if {cond} {{ Finding::hit(\"y\") }} else {{ Finding::pass() }}");
    let admitted = compile("reads \"/t\"", &body);
    match run_on_this_stack(&admitted, &with_file(content)).outcome {
        Ok(Finding::Hit("y")) => true,
        Ok(Finding::Pass) => false,
        other => panic!("{cond}: {other:?}"),
    }
}

/// 一串文字正好是这几段。
fn pieces(content: &[u8], seq: &str, want: &[&str]) {
    let literal = |s: &str| format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\"").replace('\n', "\\n").replace('\r', "\\r"));
    for (i, w) in want.iter().enumerate() {
        assert!(holds(content, &format!("match {seq}.nth({i}) {{ Some({}) => true, _ => false }}", literal(w))), "{seq} 第 {i} 段不是 {w:?}");
    }
    assert!(holds(content, &format!("match {seq}.nth({}) {{ None => true, _ => false }}", want.len())), "{seq} 不止 {} 段", want.len());
}

#[test]
fn cutting_text() {
    pieces(b"a\nb", "t.lines()", &["a", "b"]);
    // 最后一个换行后面不算一行；`\r\n` 两个字符一起去掉，单独的 `\r` 留着。
    pieces(b"a\r\n\nb\r\n", "t.lines()", &["a", "", "b"]);
    pieces(b"a\rb", "t.lines()", &["a\rb"]);
    pieces(b"", "t.lines()", &[]);
    pieces(b"\n", "t.lines()", &[""]);
    pieces(b"a:b::c:", "t.split(\":\")", &["a", "b", "", "c", ""]);
    pieces(b"aaa", "t.split(\"aa\")", &["", "a"]);
    pieces(b"", "t.split(\":\")", &[""]);
    // 空的分隔符不切。
    pieces(b"abc", "t.split(\"\")", &["abc"]);
    pieces("一，二".as_bytes(), "t.split(\"，\")", &["一", "二"]);
    assert!(holds(b"a:b", "match t.split(\":\").nth(-1) { None => true, _ => false }"));
}

#[test]
fn asking_about_text() {
    for (content, cond, want) in [
        (&b"PermitRootLogin yes"[..], "t.starts_with(\"Permit\")", true),
        (b"PermitRootLogin yes", "t.starts_with(\"permit\")", false),
        (b"PermitRootLogin yes", "t.ends_with(\"yes\")", true),
        (b"yes", "t.ends_with(\"yes yes\")", false),
        (b"yes", "t.contains(\"\")", true),
        (b"abc", "t.contains(\"bc\")", true),
        (b"abc", "t.contains(\"cb\")", false),
        (b"", "t.is_empty()", true),
        (b" ", "t.is_empty()", false),
        (b" \t\r\n x y \n", "t.trim() == \"x y\"", true),
        // 全角空格也是空白。
        ("\u{3000}x\u{3000}".as_bytes(), "t.trim() == \"x\"", true),
        (b"TelnetD", "t.eq_ignore_case(\"telnetd\")", true),
        // 只有英文字母不分大小写。
        ("É".as_bytes(), "t.eq_ignore_case(\"é\")", false),
        (b"root:x", "match t.strip_prefix(\"root:\") { Some(\"x\") => true, _ => false }", true),
        (b"root:x", "match t.strip_prefix(\"x\") { None => true, _ => false }", true),
        (b"a:b:c", "match t.split_once(\":\") { Some((\"a\", \"b:c\")) => true, _ => false }", true),
        (b"abc", "match t.split_once(\":\") { None => true, _ => false }", true),
        (b"abc", "match t.split_once(\"\") { Some((\"\", \"abc\")) => true, _ => false }", true),
    ] {
        assert_eq!(holds(content, cond), want, "{cond}");
    }
}

#[test]
fn numbers_in_text() {
    for (content, want) in [("0", Some(0)), ("007", Some(7)), ("+5", Some(5)), ("-5", Some(-5)), ("9223372036854775807", Some(i64::MAX)), ("9223372036854775808", None), ("", None), (" 1", None), ("1 ", None), ("1_000", None), ("0x10", None), ("-", None), ("１", None)] {
        let pattern = want.map_or("None".to_string(), |n| format!("Some({n})"));
        assert!(holds(content.as_bytes(), &format!("match t.parse_int() {{ {pattern} => true, _ => false }}")), "{content:?}");
    }
}

/// 目录：按名字的顺序，一项不少；读不了的那一项自己是 `Err`；超了就整个是 `TooBig`。
#[test]
fn a_directory_of_files() {
    let system = Sandbox::parse("file /d/b two\nfile /d/a one\nfile /d/sub/x deep\nfile /dd no\ndir /empty/\nfile /plain x").unwrap();
    let ask = |dir: &str, max: u32, body: &str| {
        let admitted = compile(&format!("reads \"{dir}\""), &format!("match fs::read_dir(\"{dir}\", max: {max}) {{ {body} }}"));
        let ran = run_on_this_stack(&admitted, &system);
        (ran.outcome == Ok(Finding::Hit("y")), ran.steps, ran.bytes, admitted.steps())
    };
    let yes = |dir: &str, max: u32, pattern: &str| ask(dir, max, &format!("{pattern} => Finding::hit(\"y\"), _ => Finding::pass()")).0;
    for (i, item) in ["(\"a\", Ok(\"one\"))", "(\"b\", Ok(\"two\"))", "(\"sub\", Err(FsError::NotFile))"].iter().enumerate() {
        assert!(ask("/d/", 6, &format!("Ok(all) => match all.nth({i}) {{ Some({item}) => Finding::hit(\"y\"), _ => Finding::pass() }}, Err(_) => Finding::pass()")).0, "{item}");
    }
    assert!(ask("/d/", 6, "Ok(all) => match all.nth(3) { None => Finding::hit(\"y\"), _ => Finding::pass() }, Err(_) => Finding::pass()").0);
    assert!(yes("/d/", 5, "Err(FsError::TooBig)") && yes("/none/", 9, "Err(FsError::NotFound)") && yes("/plain/", 9, "Err(FsError::NotFile)") && yes("/empty/", 1, "Ok(_)"));
    // 实际花的：match 1 + 调用 1 + 路径 1 + 数字 1 + 碰系统 64 + 三项各 64 + 扫 6 个字节 1 + 模式 Ok(_) 2 + 调用和文字 2。
    let (hit, steps, bytes, worst) = ask("/d/", 6, "Ok(_) => Finding::hit(\"y\"), Err(_) => Finding::pass()");
    assert_eq!((hit, steps, bytes), (true, 4 + 64 + 3 * 64 + 1 + 2 + 2, 6));
    // 最坏的：256 项，两支的模式都算；6 个字节往上取整最多多收 63 粒。
    assert_eq!(worst, 4 + 64 + 256 * 64 + 4 + 2 + 2);
}

/// 系统那一侧没守约：给多了，不能当成一份正常的结果。
#[test]
fn a_directory_longer_than_promised_is_not_used() {
    struct Lying(usize, usize, usize);
    impl System for Lying {
        fn read_dir(&self, _: &str, _: u64, _: usize) -> Result<Vec<Entry>, FsFail> {
            Ok((0..self.0).map(|_| (vec![b'n'; self.1], Ok(vec![b'x'; self.2]))).collect())
        }
        fn read(&self, _: &str, _: u64) -> Result<Vec<u8>, FsFail> {
            unreachable!()
        }
        fn mode(&self, _: &str) -> Result<u32, FsFail> {
            unreachable!()
        }
        fn exists(&self, _: &str) -> Result<bool, String> {
            unreachable!()
        }
        fn listeners(&self) -> Result<Vec<Listener>, String> {
            unreachable!()
        }
        fn procs(&self) -> Result<Vec<Proc>, String> {
            unreachable!()
        }
    }
    let admitted = compile("reads \"/d/\"", "match fs::read_dir(\"/d/\", max: 512) { Ok(_) => Finding::pass(), Err(FsError::TooBig) => Finding::hit(\"大\"), Err(_) => Finding::hit(\"别的\") }");
    for (system, want) in [(Lying(256, 255, 2), Finding::Pass), (Lying(257, 1, 0), Finding::Hit("大")), (Lying(1, 1, 513), Finding::Hit("大")), (Lying(1, 256, 1), Finding::Hit("别的"))] {
        assert_eq!(run_on_this_stack(&admitted, &system).outcome, Ok(want));
    }
}

#[test]
fn arithmetic() {
    for (cond, want) in [
        // 除法向零取整，余数的符号跟着被除数。
        ("-7 / 2 == -3", true),
        ("-7 % 2 == -1", true),
        ("7 / -2 == -3", true),
        ("7 % -2 == 1", true),
        ("2 + 3 * 4 == 14", true),
        ("6 & 3 == 2", true),
        ("6 | 3 == 7", true),
        ("-1 < 0 && 0 <= 0 && 1 > 0 && 0 >= 0 && 1 != 2", true),
        ("true == false", false),
        ("true != false", true),
        ("0o17 == 15", true),
    ] {
        assert_eq!(holds(b"", &format!("t.is_empty() && {cond}")), want, "{cond}");
    }
}

/// 不是 UTF-8 的字节各换成一个 `?`，长度不变，前后的文字照样读得到。
#[test]
fn bytes_that_are_not_text() {
    assert!(holds(b"a\xffb\xe4\xb8", "t == \"a?b??\""));
    assert!(holds(b"\xc0\x80root", "t == \"??root\""));
    assert!(holds("中\u{0}文".as_bytes(), "t.starts_with(\"中\") && t.ends_with(\"文\")"));
}

#[test]
fn why_a_file_could_not_be_read() {
    struct Failing(FsFail);
    impl System for Failing {
        fn read_dir(&self, _: &str, _: u64, _: usize) -> Result<Vec<Entry>, FsFail> {
            Err(self.0)
        }
        fn read(&self, _: &str, _: u64) -> Result<Vec<u8>, FsFail> {
            Err(self.0)
        }
        fn mode(&self, _: &str) -> Result<u32, FsFail> {
            Err(self.0)
        }
        fn exists(&self, _: &str) -> Result<bool, String> {
            Err("看不了".into())
        }
        fn listeners(&self) -> Result<Vec<Listener>, String> {
            Err("没有表".into())
        }
        fn procs(&self) -> Result<Vec<Proc>, String> {
            Err("没有表".into())
        }
    }
    for (call, contract) in [("fs::read(\"/t\", max: 9)", "reads \"/t\""), ("fs::read_dir(\"/t/\", max: 9)", "reads \"/t/\""), ("fs::mode(\"/t\")", "stats \"/t\"")] {
        for (fail, word) in [(FsFail::NotFound, "NotFound"), (FsFail::Denied, "Denied"), (FsFail::TooBig, "TooBig"), (FsFail::NotFile, "NotFile"), (FsFail::Other, "Other")] {
            let admitted = compile(contract, &format!("match {call} {{ Err(FsError::{word}) => Finding::hit(\"对\"), _ => Finding::pass() }}"));
            assert_eq!(run_on_this_stack(&admitted, &Failing(fail)).outcome, Ok(Finding::Hit("对")), "{word}");
        }
    }
    // 节点给不出来的，是“查不了”，不是“没有”。
    for (contract, body, why) in [
        ("stats \"/t\"", "if fs::exists(\"/t\") { Finding::hit(\"y\") } else { Finding::pass() }", "看不了"),
        ("sees ports", "for _ in host::listeners() { return Finding::hit(\"y\"); } Finding::pass()", "没有表"),
        ("sees procs", "for _ in host::procs() { return Finding::hit(\"y\"); } Finding::pass()", "没有表"),
    ] {
        assert_eq!(run_on_this_stack(&compile(contract, body), &Failing(FsFail::Other)).outcome, Err(Stop::Unavailable(why.into())));
    }
}

/// 照价目表手算。
#[test]
fn steps_add_up() {
    let cost = |contract: &str, body: &str, system: &Sandbox| run_on_this_stack(&compile(contract, body), system).steps;
    let nothing = Sandbox::default();
    // 一个调用。
    assert_eq!(cost("", "Finding::pass()", &nothing), 1);
    // if 1、比较 1、两个数 2；走进去的那一支：调用 1、文字 1。
    assert_eq!(cost("", "if 1 < 2 { Finding::hit(\"a\") } else { Finding::pass() }", &nothing), 6);
    // 没走到的不算：if 1、&& 1、false 1；另一支是一个块 1、调用 1。
    assert_eq!(cost("", "if false && 1 < 2 { Finding::hit(\"a\") } else { Finding::pass() }", &nothing), 5);
    // let：语句 1；调用 1、路径 1、max 1、系统 64；读到的文字每 64 字节 1；模式 Ok 1、名字 1。
    // 然后 if 1、is_empty 1、变量 1；空的那一支 2，不空的那一支块 1、调用 1。
    let read = "let Ok(t) = fs::read(\"/t\", max: 4096) else { return Finding::skipped(\"x\"); }; if t.is_empty() { Finding::hit(\"y\") } else { Finding::pass() }";
    for (len, grains) in [(0, 0), (1, 1), (64, 1), (65, 2), (4096, 64)] {
        assert_eq!(cost("reads \"/t\"", read, &with_file(&vec![b'x'; len])), 70 + grains + 5, "{len}");
    }
    // for：语句 1；调用 1 + 64；每一轮：轮 1、模式 1、语句 1、if 1、比较 1、取字段 1、变量 1、数 1。最后的调用 1。
    let ports = |n: u16| Sandbox { listeners: Some((0..n).map(|port| Listener { port, process: String::new(), loopback: false, decoy: false }).collect()), ..Sandbox::default() };
    let walk = "for l in host::listeners() { if l.port == 99 { return Finding::hit(\"y\"); } } Finding::pass()";
    for n in [0, 1, 7] {
        // 循环体里只有一个 if，它是这个块的值，不是语句：每一轮 7 步。
        assert_eq!(cost("sees ports", walk, &ports(n)), 1 + 65 + 7 * u64::from(n) + 1 + 1 - 1, "{n}");
    }
}

/// 数组：收成数组、问长度、取下标、一个一个走。步数照价目表手算。
#[test]
fn arrays() {
    let go = |body: &str| {
        let admitted = compile("", body);
        let ran = run_on_this_stack(&admitted, &Sandbox::default());
        assert!(ran.steps <= admitted.steps() && ran.bytes == 0, "{body}");
        let said = match ran.outcome {
            Ok(Finding::Hit(_)) => "命中",
            Ok(Finding::Pass) => "没发现",
            Ok(Finding::Skipped(_)) => "查不了",
            Err(_) => "停了",
        };
        (said, ran.steps, admitted.bytes())
    };
    let parts = |text: &str, rest: &str| format!("let Some(parts) = \"{text}\".split(\":\").collect(max: 4) else {{ return Finding::skipped(\"x\"); }}; {rest}");
    let third = "if parts.len() > 2 && parts[2] == \"c\" { Finding::hit(\"y\") } else { Finding::pass() }";
    // let：语句 1；collect 1、split 1、两段文字 2、切一遍（5 + 1 个字节）1、数字 1、收的时候从头再切一遍（5 个字节）1、收进来三个 3；模式 Some 1、名字 1。
    // if 1、&& 1；左边：比较 1、len 1、变量 1、数 1；右边：比较 1、下标 1、数 1、文字 1、比两段文字 1；走进去的那一支 2。
    // 内存是事先算好的：parts 这个变量 4 × 16 字节，collect 那个式子 4 × 16 字节。
    assert_eq!(go(&parts("a:b:c", third)), ("命中", 13 + 13, 128));
    // 只有两段：右边不看。if 1、&& 1、左边 4；另一支是一个块 1、调用 1。收进来两个。
    assert_eq!(go(&parts("a:b", third)), ("没发现", 12 + 8, 128));
    // 正好 4 段：收得下。
    assert_eq!(go(&parts("a:b:c:d", third)), ("命中", 14 + 13, 128));
    // 5 段：收到第 4 个以后看见还有，整个是 None，不是悄悄只收前 4 个。收了 4 个付 4 步；模式只试了 Some 1；else 里：语句 1、return 1、调用 1、文字 1。
    assert_eq!(go(&parts("a:b:c:d:e", third)), ("查不了", 12 + 1 + 4, 128));
    // 直接写出来的数组；按下标走一遍，再一个一个走一遍。
    // let ports：语句 1、数组 1、三个数 3、模式 1。let mut n：3。
    // 第一个 for：语句 1、两头 3（数 1、len 1、变量 1）；每圈：圈 1、模式 1、if 1、比较 1、下标 1、变量 1、数 1；443 那一圈再加语句 1、加法 3。
    // 第二个 for：语句 1、变量 1；每圈：圈 1、模式 1、if 1、比较 3；80 那一圈再加 4。
    // 最后：if 1、比较 3、走进去的那一支 2。
    let walk = "let ports = [22, 80, 443]; let mut n = 0; for i in 0..ports.len() { if ports[i] > 100 { n += 1; } } for p in ports { if p == 80 { n += 10; } } if n == 11 { Finding::hit(\"y\") } else { Finding::pass() }";
    assert_eq!(go(walk), ("命中", 6 + 3 + 4 + (3 * 7 + 4) + 2 + (3 * 6 + 4) + 6, 24 + 24));
    // 成员是元组；数组放在元组里、放在 Option 里、换个名字，都是同一个数组。
    let moved = "let a = [(\"甲\", 1), (\"乙\", 2)]; let b = (a, 7); let (c, _) = b; let d = Some(c); match d { Some(e) => { let (name, n) = e[1]; if name == \"乙\" && n == e.len() { Finding::hit(\"y\") } else { Finding::pass() } }, None => Finding::skipped(\"x\") }";
    assert_eq!(go(moved).0, "命中");
}

/// 调用自己定义的函数。步数照价目表手算：调用 1 步，参数照算，函数体走到哪算到哪。
#[test]
fn calling_a_function() {
    let ask = |fns: &str, cond: &str| {
        let admitted = compile_with(fns, &format!("if {cond} {{ Finding::hit(\"y\") }} else {{ Finding::pass() }}"));
        let ran = run_on_this_stack(&admitted, &Sandbox::default());
        assert!(ran.steps <= admitted.steps(), "{cond}");
        (ran.outcome == Ok(Finding::Hit("y")), ran.steps)
    };
    // if 1、比较 1、调用 1、参数 1；函数体：加 1、两个变量 2；数 1；走进去的那一支 2。
    assert_eq!(ask("fn twice(n: Int) -> Int { n + n }", "twice(4) == 8"), (true, 10));
    assert_eq!(ask("fn twice(n: Int) -> Int { n + n }", "twice(4) == 9"), (false, 10));
    // 提前 return：后面的不走。函数体：语句 1、if 1、比较 3、语句 1、return 1、数 1 = 8；外面 if 1、比较 1、调用 1、参数 1、数 1、那一支 2。
    let clamp = "fn clamp(n: Int) -> Int { if n > 9 { return 9; } n }";
    assert_eq!(ask(clamp, "clamp(50) == 9"), (true, 7 + 8));
    // 没有提前离开：语句 1、if 1、比较 3、最后的 n 1 = 6。
    assert_eq!(ask(clamp, "clamp(5) == 5"), (true, 7 + 6));
    // 函数在循环里 return：离开的是函数，不是 check。
    // for 的头 3；i 从 0 到 3 每圈 8（圈 1、模式 1、if 1、比较 1、乘 1、三个变量 3）；i 是 4 的那一圈再加 3（语句、return、变量）。
    assert_eq!(ask("fn root(n: Int) -> Int { for i in 0..10 { if i * i > n { return i; } } 10 }", "root(10) == 4"), (true, 7 + 3 + 4 * 8 + 11));
    // 一圈都没有离开：走满 10 圈，再加最后的 10。
    assert_eq!(ask("fn root(n: Int) -> Int { for i in 0..10 { if i * i > n { return i; } } 10 }", "root(99) == 10"), (true, 7 + 3 + 10 * 8 + 1));
    // 函数里调用函数，参数是文字。on：match 1、split_once 1、变量 1、文字 1、扫 8 个字节 1；模式 4 个节点（Some、元组、_、v）；
    // 调用 is_yes 1、参数 1；is_yes：比 1、trim 1、变量 1、扫 1、文字 1、扫 1。外面 if 1、调用 1、参数 1、那一支 2。
    let yes = "fn is_yes(v: Str) -> Bool { v.trim().eq_ignore_case(\"yes\") } fn on(line: Str) -> Bool { match line.split_once(\"=\") { Some((_, v)) => is_yes(v), None => false } }";
    assert_eq!(ask(yes, "on(\"a= YES \")"), (true, 5 + 5 + 4 + 2 + 6));
    // 没有等号：match 1、split_once 3、扫 1；试 Some 1、试 None 1；false 1。
    assert_eq!(ask(yes, "on(\"a\")"), (false, 5 + 5 + 2 + 1));
    // 同一个函数调用两次，各用各的参数；前一次的不会留到后一次。
    assert_eq!(ask(clamp, "clamp(50) + clamp(3) == 12"), (true, 7 + 1 + 8 + 2 + 6));
}

/// 函数上的契约只在核对的时候看。执行起来和没有契约时一步都不差；变的只是事先算出来的上界。
#[test]
fn a_contract_is_checked_before_the_run_not_during_it() {
    let ask = |fns: &str, cond: &str| {
        let admitted = compile_with(fns, &format!("if {cond} {{ Finding::hit(\"y\") }} else {{ Finding::pass() }}"));
        assert_eq!(admitted.program().version(), if fns.contains(" max ") || fns.contains("requires") || fns.contains("ensures") { 2 } else { 1 });
        let ran = run_on_this_stack(&admitted, &Sandbox::default());
        (ran.outcome == Ok(Finding::Hit("y")), ran.steps, admitted.steps())
    };
    // 和 `calling_a_function` 里同样的程序、同样的数：实际花的步数没有变。这两个的上界也没有变（函数体里没有跟着参数走的东西）。
    assert_eq!(ask("fn twice(n: Int) -> Int requires n >= 0 && n <= 9 ensures result <= 18 { n + n }", "twice(4) == 8"), (true, 10, 10));
    // 上界不去分“离开了以后后面的就不走了”：语句 1、if 1、比较 3、离开的那一支 3、最后的 n 1，一共 9（不带契约时也是这个数）。
    assert_eq!(ask("fn clamp(n: Int) -> Int ensures result <= 9 { if n > 9 { return 9; } n }", "clamp(5) == 5"), (true, 7 + 6, 7 + 9));
    assert_eq!(ask("fn clamp(n: Int) -> Int { if n > 9 { return 9; } n }", "clamp(5) == 5"), (true, 7 + 6, 7 + 9));
    let yes = "fn is_yes(v: Str max 64) -> Bool { v.trim().eq_ignore_case(\"yes\") } fn on(line: Str max 64) -> Bool { match line.split_once(\"=\") { Some((_, v)) => is_yes(v), None => false } }";
    let (said, steps, _) = ask(yes, "on(\"a= YES \")");
    assert_eq!((said, steps), (true, 5 + 5 + 4 + 2 + 6));
    // 圈数跟着参数走的：实际还是照这一次给的 3 走（函数体 3 + 3 + 6 × 3 + 1），上界照契约里最大的 10 算。
    let count = "fn count(n: Int) -> Int { let mut s = 0; for _ in 0..n { s += 1; } s }";
    assert_eq!(ask(count, "count(3) > 0"), (true, 7 + 7 + 6 * 3, 7 + 7 + 6 * 3));
    assert_eq!(ask(&count.replace("-> Int", "-> Int requires n >= 0 && n <= 10"), "count(3) > 0"), (true, 7 + 7 + 6 * 3, 7 + 7 + 6 * 10));
}

#[test]
fn traps_are_not_shown_and_long_tables_are_not_cut() {
    let admitted = compile("sees ports", "for l in host::listeners() { if l.port == 23 { return Finding::hit(\"y\"); } } Finding::pass()");
    let port = |port, decoy| Listener { port, process: "p".into(), loopback: false, decoy };
    let run = |all: Vec<Listener>| run_on_this_stack(&admitted, &Sandbox { listeners: Some(all), ..Sandbox::default() }).outcome.map(|f| f == Finding::Hit("y"));
    assert_eq!(run(vec![port(23, true), port(22, false)]), Ok(false));
    assert_eq!(run(vec![port(23, true), port(23, false)]), Ok(true));
    // 诱捕端口不占名额；真的超了就说查不了。
    let mut all = vec![port(22, false); 1024];
    all.extend(vec![port(23, true); 9]);
    assert_eq!(run(all.clone()), Ok(false));
    all.push(port(22, false));
    assert_eq!(run(all), Err(Stop::TableTooLong { what: "监听端口表", len: 1025, max: 1024 }));

    let admitted = compile("sees procs", "for p in host::procs() { if p.name == \"x\" { return Finding::hit(\"y\"); } } Finding::pass()");
    let run = |n: u32| run_on_this_stack(&admitted, &Sandbox { procs: Some((0..n).map(|pid| Proc { pid, name: "a".into() }).collect()), ..Sandbox::default() }).outcome;
    assert_eq!(run(4096), Ok(Finding::Pass));
    assert_eq!(run(4097), Err(Stop::TableTooLong { what: "进程表", len: 4097, max: 4096 }));
}

#[test]
fn long_names_are_cut_at_a_character() {
    // 一个汉字 3 个字节：64 字节放得下 21 个，剩 1 个字节不要。
    let admitted = compile("sees procs", &format!("for p in host::procs() {{ if p.name == \"{}\" {{ return Finding::hit(\"y\"); }} }} Finding::pass()", "长".repeat(21)));
    let system = Sandbox { procs: Some(vec![Proc { pid: 1, name: "长".repeat(40) }]), ..Sandbox::default() };
    assert_eq!(run_on_this_stack(&admitted, &system).outcome, Ok(Finding::Hit("y")));
}

/// 表整次检查只取一次；文件每次都真的去读，而且给多了也不收。
#[test]
fn how_often_the_system_is_asked() {
    #[derive(Default)]
    struct Counting {
        tables: Cell<u32>,
        reads: Cell<u32>,
    }
    impl System for Counting {
        fn read_dir(&self, _: &str, _: u64, _: usize) -> Result<Vec<Entry>, FsFail> {
            unreachable!()
        }
        fn read(&self, _: &str, max: u64) -> Result<Vec<u8>, FsFail> {
            self.reads.set(self.reads.get() + 1);
            Ok(vec![b'x'; max as usize + 1])
        }
        fn mode(&self, _: &str) -> Result<u32, FsFail> {
            unreachable!()
        }
        fn exists(&self, _: &str) -> Result<bool, String> {
            unreachable!()
        }
        fn listeners(&self) -> Result<Vec<Listener>, String> {
            unreachable!()
        }
        fn procs(&self) -> Result<Vec<Proc>, String> {
            self.tables.set(self.tables.get() + 1);
            Ok((0..5).map(|pid| Proc { pid, name: String::new() }).collect())
        }
    }
    let system = Counting::default();
    let admitted = compile("reads \"/t\" sees procs", "for a in host::procs() { for b in host::procs() { if a.pid > b.pid { match fs::read(\"/t\", max: 8) { Err(FsError::TooBig) => {}, _ => return Finding::hit(\"y\") } } } } Finding::pass()");
    let ran = run_on_this_stack(&admitted, &system);
    assert_eq!((ran.outcome, ran.bytes), (Ok(Finding::Pass), 0));
    assert_eq!((system.tables.get(), system.reads.get()), (1, 10));
}

fn example(name: &str) -> Admitted {
    let text = std::fs::read_to_string(format!("{}/../../examples/{name}.wye", env!("CARGO_MANIFEST_DIR"))).unwrap();
    // 前端找到的理由跟着程序走（第 16 个样例有一条）：几丁拿到的是带着理由的那一个。
    let (program, ..) = wye_bounds::check_source(&text, None).map_err(|e| format!("{e:?}")).unwrap();
    chitin::check(program).unwrap_or_else(|e| panic!("{e} {name}"))
}

/// 二十个样例，各在有问题和没问题的环境里跑一遍；要读文件的，再试一次读不到。
#[test]
fn the_examples_say_what_they_should() {
    let hit = |m| Ok(Finding::Hit(m));
    let skipped = |m| Ok(Finding::Skipped(m));
    let pass = Ok(Finding::Pass);
    let sshd = "file /etc/ssh/sshd_config";
    let root = hit("sshd 允许 root 用密码登录");
    let (d, inc) = ("/etc/ssh/sshd_config.d/", "Include /etc/ssh/sshd_config.d/*.conf");
    let included = format!("{sshd} {inc}\\nPermitRootLogin yes\\n");
    let fstab = "file /etc/fstab";
    let defs = "file /etc/login.defs";
    let ports = "file /etc/sysctl.conf net.ipv4.ip_local_port_range";
    let passwd = "file /etc/passwd";
    let group = "file /etc/group";
    let (two, odd) = ("本机端口范围写得不对：要两个数字", "本机端口范围写得不对：上限比下限小，或者超出了 1 到 65535");
    let cases: Vec<(&str, String, Result<Finding, Stop>)> = vec![
        ("01_file_exists", "file /etc/ld.so.preload x".into(), hit("存在 /etc/ld.so.preload")),
        ("01_file_exists", "".into(), pass.clone()),
        ("02_file_contains", format!("{sshd} a\\nPermitRootLogin yes\\n"), hit("sshd_config 里有 PermitRootLogin yes")),
        ("02_file_contains", format!("{sshd} PermitRootLogin no"), pass.clone()),
        ("02_file_contains", "".into(), pass.clone()),
        ("03_file_lacks", "file /etc/sysctl.conf vm.swappiness = 1".into(), hit("sysctl.conf 里没有打开 SYN cookies")),
        ("03_file_lacks", "file /etc/sysctl.conf net.ipv4.tcp_syncookies = 1".into(), pass.clone()),
        ("04_file_mode", "mode /etc/shadow 0644".into(), hit("/etc/shadow 能被属主以外的用户读")),
        ("04_file_mode", "mode /etc/shadow 0600".into(), pass.clone()),
        ("05_port_listening", "port 22 any sshd\nport 23 any telnetd".into(), hit("有进程在非回环地址上监听 23 端口")),
        ("05_port_listening", "port 23 loopback telnetd\ndecoy 23 any trap".into(), pass.clone()),
        ("06_process_running", "proc 1 init\nproc 9 TELNETD".into(), hit("telnetd 在运行")),
        ("06_process_running", "proc 1 init".into(), pass.clone()),
        ("06_process_running", "".into(), Err(Stop::Unavailable("没有给出进程表".into()))),
        ("07_ssh_password_login", format!("{sshd} #x\\n  PasswordAuthentication yes\\n"), hit("sshd 允许密码登录")),
        ("07_ssh_password_login", format!("{sshd} #PasswordAuthentication yes\\nPasswordAuthentication no\\n"), pass.clone()),
        ("07_ssh_password_login", "".into(), skipped("读不到文件")),
        ("08_uid0_accounts", "file /etc/passwd root:x:0:0::/:\\nbad\\neve:x:0:0::/:\\n".into(), hit("UID 为 0 的账户不止一个")),
        ("08_uid0_accounts", "file /etc/passwd root:x:0:0::/:\\nbob:x:10:0::/:\\n".into(), pass.clone()),
        ("09_empty_password", "file /etc/shadow root:!:1::\\neve::1::\\n".into(), hit("有账户的密码是空的")),
        ("09_empty_password", "file /etc/shadow root:!:1::\\neve:*:1::\\n".into(), pass.clone()),
        ("10_database_ports_exposed", "port 3306 loopback mysqld\nport 6379 any redis".into(), hit("数据库端口在非回环地址上监听")),
        ("10_database_ports_exposed", "port 3306 loopback mysqld\nport 443 any nginx".into(), pass.clone()),
        ("11_password_max_days", "file /etc/login.defs # PASS_MAX_DAYS 1\\nPASS_MAX_DAYS\\t99999\\n".into(), hit("密码最长有效期超过 90 天")),
        ("11_password_max_days", "file /etc/login.defs PASS_MAX_DAYS 60".into(), pass.clone()),
        ("11_password_max_days", "file /etc/login.defs # PASS_MAX_DAYS 1".into(), hit("没有设置密码最长有效期")),
        ("12_root_password_ssh", format!("{sshd} PermitRootLogin yes\nfile /etc/shadow root:$6$x:1::"), hit("sshd 允许 root 登录，而且 root 设了密码")),
        ("12_root_password_ssh", format!("{sshd} PermitRootLogin yes\nfile /etc/shadow root:!:1::"), pass.clone()),
        ("12_root_password_ssh", format!("{sshd} PermitRootLogin no"), pass.clone()),
        ("12_root_password_ssh", format!("{sshd} PermitRootLogin yes"), skipped("读不到 /etc/shadow")),
        // 没有 Include：主文件说了算。
        ("13_ssh_root_login_effective", format!("{sshd} #PermitRootLogin no\\nPermitRootLogin yes\\n"), root.clone()),
        ("13_ssh_root_login_effective", format!("{sshd} Port 22\\nMatch User x\\nPermitRootLogin yes\\n"), pass.clone()),
        ("13_ssh_root_login_effective", "".into(), skipped("读不到 sshd_config")),
        // Include 在前：被引入的先算数，文件名小的先读；没写的才轮到主文件。
        ("13_ssh_root_login_effective", format!("{included}\nfile {d}50.conf PermitRootLogin prohibit-password"), pass.clone()),
        ("13_ssh_root_login_effective", format!("{included}\nfile {d}50.conf PermitRootLogin no\nfile {d}10.conf permitrootlogin\\tYES"), root.clone()),
        ("13_ssh_root_login_effective", format!("{included}\nfile {d}50.conf Port 22\nfile {d}README PermitRootLogin no\nfile {d}.x.conf PermitRootLogin no"), root.clone()),
        ("13_ssh_root_login_effective", format!("{included}\nfile {d}50.conf Match User x\\nPermitRootLogin no\\n"), root.clone()),
        ("13_ssh_root_login_effective", included.clone(), root.clone()),
        // 主文件里写在 Include 前面的，比被引入的先算数。
        ("13_ssh_root_login_effective", format!("{sshd} PermitRootLogin no\\n{inc}\nfile {d}1.conf PermitRootLogin yes"), pass.clone()),
        // 看不全的，说看不全。
        ("13_ssh_root_login_effective", format!("{included}\nfile {d}50.conf Include /etc/x"), skipped("被引入的文件又引入了别的文件")),
        ("13_ssh_root_login_effective", format!("{included}\nfile {d}50.conf/x y"), skipped("sshd_config.d 里有读不了的文件")),
        ("13_ssh_root_login_effective", format!("{sshd} Include /etc/x\\nPermitRootLogin yes"), skipped("sshd_config 引入了别处的文件")),
        ("14_tmp_mount_options", format!("{fstab} UUID=1 / ext4 defaults 0 1\\ntmpfs /tmp tmpfs defaults,nosuid 0 0\\n"), hit("/tmp 挂载时没有同时带 nodev、nosuid、noexec")),
        // 隔开各段的可以是几个空格，也可以是 Tab；注释掉的行不算。
        ("14_tmp_mount_options", format!("{fstab} #tmpfs /tmp tmpfs defaults 0 0\\n  tmpfs   /tmp\\ttmpfs \\t rw,nodev,nosuid,noexec 0 0\\ntmpfs /dev/shm tmpfs nodev,noexec 0 0"), hit("/dev/shm 挂载时没有同时带 nodev、nosuid、noexec")),
        ("14_tmp_mount_options", format!("{fstab} tmpfs /tmp tmpfs noexec,nodev,nosuid 0 0\\ntmpfs /dev/shm tmpfs nosuid,size=1G,nodev,noexec 0 0"), pass.clone()),
        // 选项要整个词对上：nodevice 不是 nodev。
        ("14_tmp_mount_options", format!("{fstab} tmpfs /tmp tmpfs nodevice,nosuid,noexec 0 0"), hit("/tmp 挂载时没有同时带 nodev、nosuid、noexec")),
        // 没写进 fstab 的、写不全的行，不在这项检查里。
        ("14_tmp_mount_options", format!("{fstab} UUID=1 / ext4 defaults 0 1\\ntmpfs /tmp\\n/tmp\\n\\n"), pass.clone()),
        ("14_tmp_mount_options", "".into(), skipped("读不到 /etc/fstab")),
        ("15_password_warn_age", format!("{defs} PASS_MAX_DAYS\\t90\\nPASS_MIN_DAYS 0\\nPASS_WARN_AGE   3\\n"), hit("密码到期前的提醒少于 7 天")),
        ("15_password_warn_age", format!("{defs} PASS_MAX_DAYS 10\\n#PASS_WARN_AGE 7\\nPASS_WARN_AGE 10\\n"), hit("提醒的天数不比密码的有效期短")),
        ("15_password_warn_age", format!("{defs} PASS_MAX_DAYS 90\\n  PASS_WARN_AGE \\t 14\\n"), pass.clone()),
        // 没写提醒的天数：系统默认 7 天。写了几遍的算最后一遍。
        ("15_password_warn_age", format!("{defs} PASS_MAX_DAYS 90\\n"), pass.clone()),
        ("15_password_warn_age", format!("{defs} PASS_WARN_AGE 2\\nPASS_MAX_DAYS 5\\nPASS_MAX_DAYS 60\\nPASS_WARN_AGE 30\\n"), pass.clone()),
        // 值不是数字、是负数：当作没有好好写。
        ("15_password_warn_age", format!("{defs} PASS_MAX_DAYS 90\\nPASS_WARN_AGE week\\n"), hit("密码到期前的提醒少于 7 天")),
        // 不过期（99999 和更大的数）、没写、写成负数：没有有效期可比。
        ("15_password_warn_age", format!("{defs} PASS_MAX_DAYS 99999\\nPASS_WARN_AGE 1\\n"), skipped("密码没有设置有效期，提醒的天数无从比起")),
        ("15_password_warn_age", format!("{defs} PASS_MAX_DAYS 123456789012\\nPASS_WARN_AGE 1\\n"), skipped("密码没有设置有效期，提醒的天数无从比起")),
        ("15_password_warn_age", format!("{defs} PASS_MAX_DAYS -1\\n"), skipped("密码没有设置有效期，提醒的天数无从比起")),
        ("15_password_warn_age", format!("{defs} UMASK 022\\n"), skipped("密码没有设置有效期，提醒的天数无从比起")),
        ("15_password_warn_age", "".into(), skipped("读不到 /etc/login.defs")),
        ("16_local_port_range", format!("{ports} = 32768 60999\\n"), pass.clone()),
        // 两个数字之间是 Tab、是几个空格都行；正好 4096 个端口是够的，少一个不够。
        ("16_local_port_range", format!("{ports}=1024\\t65535\\n"), pass.clone()),
        ("16_local_port_range", format!("{ports} = 40000   44095\\n"), pass.clone()),
        ("16_local_port_range", format!("{ports} = 40000 44094\\n"), hit("本机端口范围里不到 4096 个端口")),
        ("16_local_port_range", format!("{ports} = 50000 50000\\n"), hit("本机端口范围里不到 4096 个端口")),
        ("16_local_port_range", format!("{ports} = 500 60999\\n"), hit("本机端口范围的下限低于 1024，会和服务端口撞上")),
        ("16_local_port_range", format!("{ports} = 60999 32768\\n"), hit(odd)),
        ("16_local_port_range", format!("{ports} = 0 65535\\n"), hit(odd)),
        ("16_local_port_range", format!("{ports} = 1024 65536\\n"), hit(odd)),
        // 写得多大多小都不怕：相减之前已经说好了谁大谁小、各自到哪里为止。
        ("16_local_port_range", format!("{ports} = -9223372036854775808 9223372036854775807\\n"), hit(odd)),
        ("16_local_port_range", format!("{ports} = 9223372036854775807 -9223372036854775808\\n"), hit(odd)),
        ("16_local_port_range", format!("{ports} = 1024 99999999999999999999\\n"), hit(two)),
        ("16_local_port_range", format!("{ports} = 32768\\n"), hit(two)),
        ("16_local_port_range", format!("{ports} = low 60999\\n"), hit(two)),
        // 写了几遍的算最后一遍；注释掉的不算。
        ("16_local_port_range", format!("{ports} = 500 600\\n#net.ipv4.ip_local_port_range = 1 2\\n net.ipv4.ip_local_port_range = 20000 60000\\n"), pass.clone()),
        ("16_local_port_range", "file /etc/sysctl.conf ;net.ipv4.ip_local_port_range = 1 2\\nvm.swappiness = 1\\n".into(), skipped("没有设置本机端口范围，用的是系统默认的")),
        ("16_local_port_range", "".into(), skipped("读不到 /etc/sysctl.conf")),
        ("17_system_account_shell", format!("{passwd} root:x:0:0:root:/root:/bin/bash\\ndaemon:x:1:1:daemon:/usr/sbin:/usr/sbin/nologin\\nbob:x:1000:1000::/home/bob:/bin/bash\\n"), pass.clone()),
        ("17_system_account_shell", format!("{passwd} root:x:0:0:root:/root:/bin/bash\\n\\nsync:x:4:65534:sync:/bin:/bin/sync\\nwww:x:33:33::/var/www: /bin/false \\n"), pass.clone()),
        ("17_system_account_shell", format!("{passwd} root:x:0:0:root:/root:/bin/bash\\nmysql:x:27:27::/var/lib/mysql:/bin/bash\\n"), hit("有系统账号带着能登录的 shell")),
        // shell 那一段是空的，登录时用的是 /bin/sh；这里照程序写的，空的不算。
        ("17_system_account_shell", format!("{passwd} games:x:5:60:games:/usr/games:\\n"), pass.clone()),
        // 段数不对的行：多了是 None（不会悄悄只看前七段），少了是数组不够长——都在取下标之前就离开了。
        ("17_system_account_shell", format!("{passwd} mysql:x:27:27::/var/lib/mysql:/bin/bash:extra\\n"), hit("/etc/passwd 里有一行不止七段")),
        ("17_system_account_shell", format!("{passwd} mysql:x:27:27::/var/lib/mysql\\n"), hit("/etc/passwd 里有一行不到七段")),
        ("17_system_account_shell", format!("{passwd} x\\n"), hit("/etc/passwd 里有一行不到七段")),
        ("17_system_account_shell", format!("{passwd} mysql:x:abc:27::/var/lib/mysql:/bin/bash\\n"), hit("/etc/passwd 里有一行的 UID 不是数字")),
        ("17_system_account_shell", "".into(), skipped("读不到 /etc/passwd")),
        ("18_password_hash_and_min_days", format!("{defs} ENCRYPT_METHOD SHA512\\nPASS_MIN_DAYS 1\\n"), pass.clone()),
        // 大小写都行；中间是 Tab、是几个空格都行。
        ("18_password_hash_and_min_days", format!("{defs} ENCRYPT_METHOD\\tyescrypt\\n  PASS_MIN_DAYS   7\\n"), pass.clone()),
        // 没写的按系统默认：DES、0 天。
        ("18_password_hash_and_min_days", format!("{defs} PASS_MIN_DAYS 1\\n"), hit("密码的哈希算法不是 SHA512 或 YESCRYPT")),
        ("18_password_hash_and_min_days", format!("{defs} ENCRYPT_METHOD MD5\\nPASS_MIN_DAYS 1\\n"), hit("密码的哈希算法不是 SHA512 或 YESCRYPT")),
        ("18_password_hash_and_min_days", format!("{defs} ENCRYPT_METHOD SHA512\\n"), hit("改完密码马上就能再改回去（PASS_MIN_DAYS 小于 1）")),
        ("18_password_hash_and_min_days", format!("{defs} ENCRYPT_METHOD SHA512\\nPASS_MIN_DAYS 0\\n"), hit("改完密码马上就能再改回去（PASS_MIN_DAYS 小于 1）")),
        ("18_password_hash_and_min_days", format!("{defs} ENCRYPT_METHOD SHA512\\nPASS_MIN_DAYS -1\\n"), hit("改完密码马上就能再改回去（PASS_MIN_DAYS 小于 1）")),
        // 写了几遍的算最后一遍；注释掉的不算。
        ("18_password_hash_and_min_days", format!("{defs} ENCRYPT_METHOD MD5\\nENCRYPT_METHOD SHA512\\nPASS_MIN_DAYS 0\\nPASS_MIN_DAYS 2\\n"), pass.clone()),
        ("18_password_hash_and_min_days", format!("{defs} #ENCRYPT_METHOD MD5\\nENCRYPT_METHOD SHA512\\nPASS_MIN_DAYS 1\\n# PASS_MIN_DAYS 0\\n"), pass.clone()),
        // 名字要整个对上；没有写值、值不是数（大得装不下的也是）的那一行当没写，原来的不动。
        ("18_password_hash_and_min_days", format!("{defs} ENCRYPT_METHOD SHA512\\nPASS_MIN_DAYS 3\\nPASS_MIN_DAYSX 0\\nENCRYPT_METHODS MD5\\n"), pass.clone()),
        ("18_password_hash_and_min_days", format!("{defs} ENCRYPT_METHOD SHA512\\nPASS_MIN_DAYS 3\\nPASS_MIN_DAYS soon\\nENCRYPT_METHOD\\n"), pass.clone()),
        ("18_password_hash_and_min_days", format!("{defs} ENCRYPT_METHOD SHA512\\nPASS_MIN_DAYS 99999999999999999999\\n"), hit("改完密码马上就能再改回去（PASS_MIN_DAYS 小于 1）")),
        ("18_password_hash_and_min_days", "".into(), skipped("读不到 /etc/login.defs")),
        // 只写了一遍、一遍都没写、写了两遍一样的：都没有问题。值前面空几格不算不一样。
        ("19_root_login_written_twice", format!("{sshd} Port 22\\nPermitRootLogin no\\n"), pass.clone()),
        ("19_root_login_written_twice", format!("{sshd} Port 22\\n"), pass.clone()),
        ("19_root_login_written_twice", format!("{sshd} PermitRootLogin no\\nPort 22\\n  PermitRootLogin    no\\n"), pass.clone()),
        // 前后不一样：不管哪一遍在前。第一遍不在第一行的时候，回头取的是它那一行，不是第 0 行。
        ("19_root_login_written_twice", format!("{sshd} PermitRootLogin no\\nPort 22\\nPermitRootLogin yes\\n"), hit("PermitRootLogin 写了不止一遍，前后不一样：生效的是第一遍")),
        ("19_root_login_written_twice", format!("{sshd} Port 22\\nPermitRootLogin yes\\nPermitRootLogin yes\\nPermitRootLogin no\\n"), hit("PermitRootLogin 写了不止一遍，前后不一样：生效的是第一遍")),
        ("19_root_login_written_twice", format!("{sshd} PermitRootLogin yes\\nPort 22\\nPermitRootLogin yes\\n"), pass.clone()),
        // 注释掉的不算；名字要整个对上；Match 块里的不算。
        ("19_root_login_written_twice", format!("{sshd} #PermitRootLogin yes\\nPermitRootLogin no\\nPermitRootLoginX yes\\n"), pass.clone()),
        ("19_root_login_written_twice", format!("{sshd} PermitRootLogin no\\nMatch User ops\\n  PermitRootLogin yes\\n"), pass.clone()),
        ("19_root_login_written_twice", "".into(), skipped("读不到文件")),
        // 用户名里只有字母、数字和那几个符号：没有问题。机器账号结尾的 $、空的名字、没有冒号的行都不算。
        ("20_odd_account_names", format!("{passwd} root:x:0:0::/:\\nbob_2:x:10:0::/:\\nhost-1.lan$:x:11:0::/:\\n"), pass.clone()),
        ("20_odd_account_names", format!("{passwd} :x:0:0::/:\\nno colon here\\n\\n"), pass.clone()),
        // 空格、制表符、不是 ASCII 的字（这里的 о 是西里尔字母，看起来和 root 一样）。
        ("20_odd_account_names", format!("{passwd} root:x:0:0::/:\\nbad name:x:10:0::/:\\n"), hit("有用户名里带着空格、控制字符或者不是 ASCII 的字符")),
        ("20_odd_account_names", format!("{passwd} root:x:0:0::/:\\nro\\tot:x:10:0::/:\\n"), hit("有用户名里带着空格、控制字符或者不是 ASCII 的字符")),
        ("20_odd_account_names", format!("{passwd} root:x:0:0::/:\\nrоot:x:0:0::/:\\n"), hit("有用户名里带着空格、控制字符或者不是 ASCII 的字符")),
        ("20_odd_account_names", format!("{passwd} root:x:0:0::/:\\nbob/../x:x:10:0::/:\\n"), hit("有用户名里带着空格、控制字符或者不是 ASCII 的字符")),
        // 正好 32 个字节可以，33 个不行——先看的是长度，里面是什么还没看。
        ("20_odd_account_names", format!("{passwd} {}:x:10:0::/:\\n", "a".repeat(32)), pass.clone()),
        ("20_odd_account_names", format!("{passwd} {}:x:10:0::/:\\n", "a".repeat(33)), hit("有用户名超过 32 个字节")),
        ("20_odd_account_names", format!("{passwd} {} x:x:10:0::/:\\n", "a".repeat(40)), hit("有用户名超过 32 个字节")),
        ("20_odd_account_names", format!("{passwd} {}", "a:x:1:1::/:\\n".repeat(300)), skipped("/etc/passwd 超过 256 行，没有查")),
        ("20_odd_account_names", "".into(), skipped("读不到 /etc/passwd")),
        // 没有成员的组、注释、空行、只写了三段的老写法：没有问题。成员那一段只有空白也算没有。
        ("21_privileged_group_members", format!("{group} root:x:0:\\ndaemon:x:1:\\n# docker:x:998:eve\\n\\ndocker:x:998:\\nold:x:5\\ndocker:x:998:  \\n"), pass.clone()),
        // 有成员的普通组不管；名字要整个对上。
        ("21_privileged_group_members", format!("{group} adm:x:4:syslog,alice\\ndockerx:x:997:alice\\n"), pass.clone()),
        ("21_privileged_group_members", format!("{group} root:x:0:alice\\n"), hit("GID 是 0 的组里有成员")),
        // 看的是 GID，不是名字：换了名字的 0 号组一样。数字两边的空白不算。
        ("21_privileged_group_members", format!("{group} wheel:x: 0 :bob,carol\\n"), hit("GID 是 0 的组里有成员")),
        ("21_privileged_group_members", format!("{group} root:x:0:\\ndocker:x:998:alice\\n"), hit("docker 组里有成员：能用 docker 的人等于有 root")),
        // 先碰到哪一条就是哪一条。
        ("21_privileged_group_members", format!("{group} docker:x:998:alice\\nroot:x:0:alice\\n"), hit("docker 组里有成员：能用 docker 的人等于有 root")),
        // 看不懂的行：没有冒号、只有两段、GID 不是数字。说查不了，不是当它没有。
        ("21_privileged_group_members", format!("{group} root:x:0:\\nnocolon\\nroot:x:0:alice\\n"), skipped("/etc/group 里有看不懂的行，没有查")),
        ("21_privileged_group_members", format!("{group} two:x\\n"), skipped("/etc/group 里有看不懂的行，没有查")),
        ("21_privileged_group_members", format!("{group} sys:x:zero:alice\\n"), skipped("/etc/group 里有看不懂的行，没有查")),
        ("21_privileged_group_members", "".into(), skipped("读不到 /etc/group")),
    ];
    for (name, facts, want) in &cases {
        let admitted = example(name);
        let ran = run_on_this_stack(&admitted, &Sandbox::parse(facts).unwrap());
        assert_eq!(&ran.outcome, want, "{name}：{facts}");
        assert!(ran.steps <= admitted.steps());
    }
    let mut covered: Vec<_> = cases.iter().map(|c| c.0).collect();
    covered.dedup();
    assert_eq!(covered.len(), 21);
}

/// `examples/modules/` 里的程序：函数是从同一个目录下的模块引入的。走的是完整的一条路，打成包、过几丁、再执行。
fn module_example(name: &str) -> (Vec<u8>, Admitted) {
    let dir = format!("{}/../../examples/modules", env!("CARGO_MANIFEST_DIR"));
    let find = |module: &str| std::fs::read_to_string(format!("{dir}/{module}.wye")).ok().map(|text| wye_syntax::Found { file: format!("{module}.wye"), text });
    let text = std::fs::read_to_string(format!("{dir}/{name}.wye")).unwrap();
    let mut sources = wye_syntax::Sources::new(format!("{name}.wye"), text);
    let (program, _, bounds) = wye_bounds::check_sources(&mut sources, &find, None).unwrap_or_else(|d| panic!("{}", d.render_in(&sources)));
    let package = pack::encode(&program).unwrap();
    let admitted = chitin::admit(&package).unwrap_or_else(|e| panic!("{name}：前端放行了，几丁没有：{e}"));
    assert_eq!((admitted.steps(), admitted.bytes()), (bounds.steps(), bounds.bytes()), "{name}");
    (package, admitted)
}

/// 模块只存在于写程序的这一侧：节点拿到的包里没有它的影子。
#[test]
fn a_program_that_uses_modules_runs_like_any_other() {
    // 同一项检查的两种写法，函数写在自己文件里的和从模块引入的：打出来的包一个字节都不差。
    let (package, _) = module_example("tmp_mount_options");
    let flat = std::fs::read_to_string(format!("{}/../../examples/14_tmp_mount_options.wye", env!("CARGO_MANIFEST_DIR"))).unwrap();
    assert_eq!(package, pack::encode(&wye_types::check_source(&flat).unwrap()).unwrap());
    // 包里也没有函数的名字：函数叫什么、是从哪个模块来的，节点不知道。
    let holds = |package: &[u8], word: &str| package.windows(word.len()).any(|w| w == word.as_bytes());
    assert!(holds(&package, "tmp_mount_options") && holds(&package, "/etc/fstab"), "检查的名字和它读的文件是在包里的");
    for word in ["field", "hardened", "has_option"] {
        assert!(!holds(&package, word), "包里有 {word}");
    }

    // 类型也只在写程序的这一侧有名字：从模块里引入的和写在自己文件里的是同一个包，包里没有它们叫什么。
    let (package, admitted) = module_example("privileged_group_members");
    let flat = std::fs::read_to_string(format!("{}/../../examples/21_privileged_group_members.wye", env!("CARGO_MANIFEST_DIR"))).unwrap();
    assert_eq!(package, pack::encode(&wye_types::check_source(&flat).unwrap()).unwrap());
    assert_eq!((admitted.program().types.len(), admitted.program().funcs.len()), (2, 1));
    for word in ["Group", "Line", "Entry", "Broken", "gid", "rest"] {
        assert!(!holds(&package, word), "包里有 {word}");
    }

    let (package, admitted) = module_example("weak_password_hash");
    // 引入的是 key_value；它调用的 field 跟着进来，没用到的 has_option 不带。
    assert_eq!(admitted.program().funcs.len(), 2);
    assert!(!holds(&package, "key_value") && !holds(&package, "field"));
    let defs = "file /etc/login.defs";
    let hit = Ok(Finding::Hit("新设的密码用过时的算法（MD5 或 DES）存"));
    let cases: Vec<(String, Result<Finding, Stop>)> = vec![
        (format!("{defs} # x\\nENCRYPT_METHOD MD5\\n"), hit.clone()),
        (format!("{defs} UMASK 022\\n  ENCRYPT_METHOD \\t DES  \\n"), hit.clone()),
        (format!("{defs} ENCRYPT_METHOD SHA512\\n#ENCRYPT_METHOD MD5\\n # ENCRYPT_METHOD DES\\n"), Ok(Finding::Pass)),
        // 名字和值都要整个词对上；只有名字没有值的行不算。
        (format!("{defs} ENCRYPT_METHOD MD5CRYPT\\nENCRYPT_METHOD_OLD MD5\\nENCRYPT_METHOD\\n"), Ok(Finding::Pass)),
        (format!("{defs} "), Ok(Finding::Pass)),
        (String::new(), Ok(Finding::Skipped("读不到 /etc/login.defs"))),
    ];
    for (facts, want) in &cases {
        let ran = run_on_this_stack(&admitted, &Sandbox::parse(facts).unwrap());
        assert_eq!(&ran.outcome, want, "{facts}");
        assert!(ran.steps <= admitted.steps());
    }
}

/// 算出来的上界离真的最坏情况有多远：给样例喂上专门为难它的文件。
#[test]
fn the_bound_on_the_website_program_is_not_far_from_the_truth() {
    let admitted = example("07_ssh_password_login");
    let mut most = 0;
    // 全是换行时行数最多，但空行走不完整个条件；一行一个字母也试一试。
    for content in [vec![b'\n'; 256 * 1024], b"x\n".repeat(128 * 1024)] {
        let mut system = Sandbox::default();
        system.files.insert("/etc/ssh/sshd_config".into(), (content, 0o600));
        let ran = run_on_this_stack(&admitted, &system);
        assert_eq!(ran.outcome, Ok(Finding::Pass));
        assert!(ran.steps <= admitted.steps());
        most = most.max(ran.steps);
    }
    println!("实际最多 {most}，上界 {}，{:.0}%", admitted.steps(), most as f64 * 100.0 / admitted.steps() as f64);
    assert!(most * 10 > admitted.steps() * 5, "{most} / {}", admitted.steps());
}

/// 探针不在节点上执行；拿它当检查跑，或者给的文字不对，都停下来，不崩。
/// 公理（S16）：探针调用程序外面的代码。外面的代码由调用探针的一方给；没给、给不出结果、交出来的不是说好的那种值、
/// 不守它的保证，这一次调用都没有结果——不是拿着那个值接着算。公理说的步数在问它之前先记上。
#[test]
fn an_axiom_is_asked_and_not_believed_blindly() {
    let text = std::fs::read_to_string(format!("{}/../../examples/probes/allow_line.wye", env!("CARGO_MANIFEST_DIR"))).unwrap();
    let probe = chitin::check(wye_bounds::check_source(&text, None).unwrap().0).unwrap();
    assert_eq!(probe.steps(), 574);
    // 外面的代码：只认斜杠后面的数。问到了什么，记下来。
    let asked = std::sync::Mutex::new(Vec::new());
    let host = |name: &str, args: &[Datum]| {
        asked.lock().unwrap().push((name.to_string(), args.to_vec()));
        match (name, args) {
            ("host_bits", [Datum::Str(net)]) => Some(Datum::Int(match net.rsplit_once('/') {
                Some((_, n)) => n.parse::<i64>().map_or(-1, |n| 32 - n),
                None => 0,
            })),
            _ => None,
        }
    };
    let some = |n| Ok(Datum::Some(Box::new(Datum::Int(n))));
    // 头一句 9 步（5 个节点、扫两次各 1 步、模式 2），第二句 9 步（4 个节点、扫 1 步、模式 4），`let net` 5 步，
    // `if net == "all"` 6 步，`let bits` 是 语句、模式、调用、参数 4 步外加公理说的 200 步，`if bits < 0` 5 步，最后 2 步。
    assert_eq!(call_with(&probe, &["  allow 203.0.113.0/24;  # 内网"], &host), (some(8), 9 + 9 + 5 + 6 + 204 + 5 + 2));
    assert_eq!(asked.lock().unwrap().as_slice(), [("host_bits".to_string(), vec![Datum::Str("203.0.113.0/24".into())])]);
    assert_eq!(call_with(&probe, &["allow 203.0.113.7;"], &host).0, some(0));
    assert_eq!(call_with(&probe, &["allow 203.0.113.0/x;"], &host).0, Ok(Datum::None));
    // 没走到公理的，给不给外面的代码都一样。
    let before = asked.lock().unwrap().len();
    for line in ["deny all;", "allow all;", "allow 203.0.113.0/24", ""] {
        assert_eq!(call_with(&probe, &[line], &host), call(&probe, &[line]), "{line}");
    }
    assert_eq!((call(&probe, &["allow all;"]).0, asked.lock().unwrap().len()), (some(128), before));

    // 没有给外面的代码：停在公理上。它说的 200 步已经记上了（后面的模式、判断、结果还没有走到）。
    let stopped = |why: &str, steps: u64, got: (Result<Datum, Stop>, u64)| match got {
        (Err(Stop::Unavailable(said)), spent) => assert!(said == why && spent == steps, "{said}（{spent} 步）"),
        other => panic!("{other:?}"),
    };
    let line = "allow 203.0.113.0/24;";
    let spent = 9 + 9 + 5 + 6 + 203;
    stopped("这里没有提供公理 `host_bits`", spent, call(&probe, &[line]));
    stopped("公理 `host_bits` 没有给出结果", spent, call_with(&probe, &[line], &|_: &str, _: &[Datum]| None));
    // 交出来的不是 Int。
    stopped("公理 `host_bits` 交出来的不是它说的 Int", spent, call_with(&probe, &[line], &|_: &str, _: &[Datum]| Some(Datum::Bool(true))));
    stopped("公理 `host_bits` 交出来的不是它说的 Int", spent, call_with(&probe, &[line], &|_: &str, _: &[Datum]| Some(Datum::Some(Box::new(Datum::Int(8))))));
    // 它保证交出 -1 到 128：两头正好的都收，出了头的不收。
    for (n, fine) in [(-1, true), (128, true), (-2, false), (129, false), (i64::MAX, false), (i64::MIN, false)] {
        let got = call_with(&probe, &[line], &move |_: &str, _: &[Datum]| Some(Datum::Int(n)));
        match fine {
            true => assert_eq!(got.0, if n < 0 { Ok(Datum::None) } else { some(n) }),
            false => stopped("公理 `host_bits` 交出来的值不守它的保证", spent, got),
        }
    }

    // 保证里说的是结果和参数之间的关系：照这一次给的参数核对。算的时候不会溢出。
    let least = "axiom fn least(a: Int, b: Int) -> Int ensures result <= a && result <= b budget steps 3;
        probe p(line: Str max 40) -> Bool budget steps 100 total { let n = match line.parse_int() { Some(n) => n, None => 0 }; least(n, 7) == n }";
    let probe = chitin::check(wye_bounds::check_source(least, None).unwrap().0).unwrap();
    let min = |_: &str, args: &[Datum]| match args {
        [Datum::Int(a), Datum::Int(b)] => Some(Datum::Int(*a.min(b))),
        _ => None,
    };
    let max = |_: &str, args: &[Datum]| match args {
        [Datum::Int(a), Datum::Int(b)] => Some(Datum::Int(*a.max(b))),
        _ => None,
    };
    assert_eq!(call_with(&probe, &["3"], &min).0, Ok(Datum::Bool(true)));
    assert_eq!(call_with(&probe, &["9"], &min).0, Ok(Datum::Bool(false)));
    assert_eq!(call_with(&probe, &["-9223372036854775808"], &min).0, Ok(Datum::Bool(true)));
    assert_eq!(call_with(&probe, &["7"], &max).0, Ok(Datum::Bool(true)));
    for line in ["3", "9", "9223372036854775807", "-9223372036854775808"] {
        assert!(matches!(call_with(&probe, &[line], &max).0, Err(Stop::Unavailable(why)) if why == "公理 `least` 交出来的值不守它的保证"), "{line}");
    }
    assert!(matches!(call_with(&probe, &["3"], &|_: &str, _: &[Datum]| Some(Datum::Int(i64::MIN))).0, Ok(Datum::Bool(false))));

    // 交出文字的公理（S17）：文字收下来接着用；比它说的长，这一次调用就没有结果。
    let host = "axiom fn host(url: Str max 64) -> Option<Str> max 8 budget steps 20;
        probe p(line: Str max 64) -> (Bool, Str) budget steps 40 total { match host(line.trim()) { Some(name) => (name.starts_with(\"db\"), name), None => (false, \"\") } }";
    let probe = chitin::check(wye_bounds::check_source(host, None).unwrap().0).unwrap();
    // 外面的代码：`//` 后面到下一个 `/` 之前的那一段。
    let cut = |_: &str, args: &[Datum]| match args {
        [Datum::Str(url)] => Some(match url.split_once("//") {
            Some((_, rest)) => Datum::Some(Box::new(Datum::Str(rest.split('/').next().unwrap_or("").to_string()))),
            None => Datum::None,
        }),
        _ => None,
    };
    let pair = |yes: bool, name: &str| Ok(Datum::Tuple(vec![Datum::Bool(yes), Datum::Str(name.into())]));
    // match 1、调用 1、参数 3（trim、变量、trim 扫的 1 步）、公理 20；Some 那一支：模式 2、元组 1、方法 1、变量 1、文字 1、扫 1 步、变量 1。
    assert_eq!(call_with(&probe, &[" http://db1/x "], &cut), (pair(true, "db1"), 25 + 8));
    assert_eq!(call_with(&probe, &["http://web/x"], &cut).0, pair(false, "web"));
    // None 那一支：两个模式都对过（Some 1、None 1），元组 1、false 1、文字 1。
    assert_eq!(call_with(&probe, &["db1"], &cut), (pair(false, ""), 25 + 5));
    // 正好 8 字节的收，9 字节的不收；步数停在公理那里（它说的 20 步已经记上）。
    assert_eq!(call_with(&probe, &["http://db345678/"], &cut).0, pair(true, "db345678"));
    match call_with(&probe, &["http://db3456789/"], &cut) {
        (Err(Stop::Unavailable(why)), 25) => assert_eq!(why, "公理 `host` 交出来的值不守它的保证：里面的文字比它说的最长 8 字节还长"),
        other => panic!("{other:?}"),
    }
    // 交出来的不是说好的那种值：文字当成了数，或者少了一层。
    for wrong in [Datum::Some(Box::new(Datum::Int(1))), Datum::Str("db".into())] {
        let got = call_with(&probe, &["x"], &move |_: &str, _: &[Datum]| Some(wrong.clone()));
        assert!(matches!(got, (Err(Stop::Unavailable(why)), 25) if why == "公理 `host` 交出来的不是它说的 Option<Str>"));
    }
    // 不交文字的公理，交了文字也不收。
    let got = call_with(&chitin::check(wye_bounds::check_source(least, None).unwrap().0).unwrap(), &["3"], &|_: &str, _: &[Datum]| Some(Datum::Str("3".into())));
    assert!(matches!(got.0, Err(Stop::Unavailable(why)) if why == "公理 `least` 交出来的不是它说的 Int"));

    // 样例 `examples/probes/proxy_pass_line.wye`：公理交出来的那段文字，探针接着比、接着交出去。
    let text = std::fs::read_to_string(format!("{}/../../examples/probes/proxy_pass_line.wye", env!("CARGO_MANIFEST_DIR"))).unwrap();
    let probe = chitin::check(wye_bounds::check_source(&text, None).unwrap().0).unwrap();
    assert_eq!(probe.steps(), 624);
    // 外面的代码：`://` 后面到下一个 `/`、`:` 之前的那一段，前面有 `用户@` 的去掉。
    let cut = |name: &str, args: &[Datum]| match (name, args) {
        ("url_host", [Datum::Str(url)]) => Some(match url.split_once("://") {
            Some((_, rest)) => {
                let host = rest.split(['/', ':']).next().unwrap_or("");
                Datum::Some(Box::new(Datum::Str(host.rsplit('@').next().unwrap_or("").to_string())))
            }
            None => Datum::None,
        }),
        _ => None,
    };
    let some = |host: &str| Ok(Datum::Some(Box::new(Datum::Str(host.into()))));
    for (line, want) in [
        ("    proxy_pass http://db.example:8080/api/;", some("db.example")),
        ("proxy_pass https://ops@backend/;  # 后台", some("backend")),
        ("proxy_pass http://localhost:3000;", Ok(Datum::None)),
        ("proxy_pass http://LocalHost/;", Ok(Datum::None)),
        ("proxy_pass http://127.0.0.1:8085/v1/;", Ok(Datum::None)),
        ("proxy_pass backend;", Ok(Datum::None)),
        ("proxy_pass http://db.example/", Ok(Datum::None)),
        ("# proxy_pass http://db.example/;", Ok(Datum::None)),
        ("", Ok(Datum::None)),
    ] {
        let (got, steps) = call_with(&probe, &[line], &cut);
        assert!(got == want && steps <= 624, "{line}：{got:?}（{steps} 步）");
    }
    // 主机名正好 255 字节的收；256 字节的，这一次调用没有结果。
    for (len, fine) in [(255, true), (256, false)] {
        let host = "h".repeat(len);
        let got = call_with(&probe, &[&format!("proxy_pass http://{host}/;")], &cut).0;
        match fine {
            true => assert_eq!(got, some(&host)),
            false => assert!(matches!(got, Err(Stop::Unavailable(why)) if why == "公理 `url_host` 交出来的值不守它的保证：里面的文字比它说的最长 255 字节还长")),
        }
    }
}

/// 按字节看文字的两个探针样例（S22）说的是对的：`next_token` 把一行一个词一个词切下来，
/// `quoted_line` 读懂带引号的值。这两件事按分隔符切都做不了。
#[test]
fn a_line_is_cut_into_tokens_byte_by_byte() {
    let load = |name: &str| {
        let text = std::fs::read_to_string(format!("{}/../../examples/probes/{name}.wye", env!("CARGO_MANIFEST_DIR"))).unwrap();
        chitin::check(wye_bounds::check_source(&text, None).unwrap().0).unwrap()
    };
    let probe = load("next_token");
    assert_eq!(probe.steps(), 393_412);
    // 把剩下的再交回去，直到没有词为止。
    let tokens = |line: &str| {
        let (mut rest, mut all) = (line.to_string(), Vec::new());
        loop {
            let (got, steps) = call(&probe, &[&rest]);
            assert!(steps <= probe.steps(), "{line}");
            match got {
                Ok(Datum::Some(found)) => match *found {
                    Datum::Tuple(parts) => match parts.as_slice() {
                        [Datum::Int(kind), Datum::Str(word), Datum::Str(after)] => {
                            // 每切一刀都往前走：这个词不是空的，剩下的是原文的结尾。
                            assert!(!word.is_empty() && after.len() < rest.len() && rest.trim().ends_with(after.as_str()), "{line}");
                            all.push((*kind, word.clone()));
                            rest = after.clone();
                        }
                        other => panic!("{line}：{other:?}"),
                    },
                    other => panic!("{line}：{other:?}"),
                },
                Ok(Datum::None) => return (all, rest),
                other => panic!("{line}：{other:?}"),
            }
        }
    };
    let cut = |line: &str| {
        let (all, rest) = tokens(line);
        (all.iter().map(|(kind, word)| format!("{kind}:{word}")).collect::<Vec<_>>().join(" "), rest)
    };
    let all = |line: &str| {
        let (said, rest) = cut(line);
        assert!(rest.trim().is_empty(), "{line}：剩下 {rest:?}");
        said
    };
    assert_eq!(all("PermitRootLogin no"), "1:PermitRootLogin 1:no");
    assert_eq!(all("  port=8080;  "), "1:port 4:= 2:8080 4:;");
    assert_eq!(all("a=1"), "1:a 4:= 2:1");
    assert_eq!(all("_x9 9x_"), "1:_x9 2:9 1:x_");
    assert_eq!(all("let s = \"a b=c\";"), "1:let 1:s 4:= 3:\"a b=c\" 4:;");
    assert_eq!(all(r#"say "he said \"hi\"" twice"#), r#"1:say 3:"he said \"hi\"" 1:twice"#);
    assert_eq!(all(r#""\\" x"#), r#"3:"\\" 1:x"#);
    assert_eq!(all("x\t+=\t-1"), "1:x 4:+ 4:= 4:- 2:1");
    assert_eq!(all(""), "");
    assert_eq!(all(" \t "), "");
    assert_eq!(all("0"), "2:0");
    assert_eq!(all("\"\""), "3:\"\"");
    // 名字后面紧跟着不是 ASCII 的字：名字切得下来，后面那个字不是词，停在那里。
    assert_eq!(cut("abc一 d"), ("1:abc".to_string(), "一 d".to_string()));
    assert_eq!(cut("名字"), (String::new(), "名字".to_string()));
    // 引号里面可以有不是 ASCII 的字：合上的引号后面切一刀，正好在两个字之间。
    assert_eq!(cut("\"一二\"三"), ("3:\"一二\"".to_string(), "三".to_string()));
    // 引号没有合上、合上的那个是被反斜杠带着的：没有词。
    assert_eq!(cut("a \"bc"), ("1:a".to_string(), " \"bc".to_string()));
    assert_eq!(cut(r#""abc\""#), (String::new(), r#""abc\""#.to_string()));
    // 最长的一行，一个字母后面全是数字（每个字节都要把「是不是字母」「是不是数字」问到底）：循环转满，也不超过算出来的上界。
    let (said, steps) = call(&probe, &[&format!("a{}", "9".repeat(4095))]);
    println!("最长的一个名字花了 {steps} 步，上界 {}", probe.steps());
    assert!(matches!(said, Ok(Datum::Some(_))) && steps <= probe.steps() && steps * 4 > probe.steps(), "{steps}");
    assert_eq!(call(&probe, &[&"a".repeat(4097)]), (Err(Stop::InputTooLong), 0));

    let probe = load("quoted_line");
    assert_eq!(probe.steps(), 225_530);
    let pair = |name: &str, value: &str| Ok(Datum::Some(Box::new(Datum::Tuple(vec![Datum::Str(name.into()), Datum::Str(value.into())]))));
    for (line, want) in [
        ("NAME=\"Ubuntu\"", pair("NAME", "Ubuntu")),
        ("PRETTY_NAME=\"Ubuntu 22.04.4 LTS\"", pair("PRETTY_NAME", "Ubuntu 22.04.4 LTS")),
        ("  ID = ubuntu  ", pair("ID", "ubuntu")),
        ("OPTS=\"-a=1 -b=\\\"x y\\\"\"", pair("OPTS", "-a=1 -b=\\\"x y\\\"")),
        ("EMPTY=\"\"", pair("EMPTY", "")),
        ("EMPTY=", pair("EMPTY", "")),
        ("名字=\"值\"", pair("名字", "值")),
        ("A=\"b\" c", Ok(Datum::None)),
        ("A=\"b", Ok(Datum::None)),
        ("A=\"b\\\"", Ok(Datum::None)),
        ("A=\"", Ok(Datum::None)),
        ("no equals sign", Ok(Datum::None)),
        ("", Ok(Datum::None)),
    ] {
        let (got, steps) = call(&probe, &[line]);
        assert!(got == want && steps <= probe.steps(), "{line}：{got:?}（{steps} 步）");
    }
}

#[test]
fn a_probe_is_called_with_text_and_never_run_as_a_check() {
    let text = "probe p(a: Str max 4, b: Str max 2) -> Option<(Str, Bool)> budget steps 99 total { match a.strip_prefix(b) { Some(rest) => Some((rest, a == b)), None => None } }";
    let probe = chitin::check(wye_types::check_source(text).unwrap()).unwrap();
    let some = |s: &str, same| Ok(Datum::Some(Box::new(Datum::Tuple(vec![Datum::Str(s.into()), Datum::Bool(same)]))));
    assert_eq!(call(&probe, &["abcd", "ab"]).0, some("cd", false));
    assert_eq!(call(&probe, &["", ""]).0, some("", true));
    assert_eq!(call(&probe, &["一x", "一"]), (Err(Stop::InputTooLong), 0));
    // match 1、方法 1、两个变量 2、扫不到 64 字节 1；模式 Some 1、None 1；最后的 None 1。
    assert_eq!(call(&probe, &["abcd", "x"]), (Ok(Datum::None), 8));
    for wrong in [&[][..], &["a"], &["a", "b", "c"]] {
        assert!(matches!(call(&probe, wrong).0, Err(Stop::Broken(_))));
    }
    assert!(matches!(run_on_this_stack(&probe, &Sandbox::default()).outcome, Err(Stop::Broken(_))));
    let check = compile("", "Finding::pass()");
    assert!(matches!(call(&check, &[]).0, Err(Stop::Broken(_))));
}

/// 自己定义的类型：造一个值、取成员、拆开、match。步数照价目表手算——和元组、Option 一个价：
/// 造一个值 1 步加各个成员，取成员 1 步，模式对上了每个节点 1 步、对不上的只算试的那 1 步。
#[test]
fn own_types() {
    let types = "enum Kind { Nil, Num(Int), Name(Str), Both(Str, Int) } struct Token { kind: Kind, at: Int }";
    let go = |fns: &str, body: &str| {
        let text = format!("{types} {fns} check t() -> Finding budget steps 1 total {{ {body} }}");
        let mut program = wye_types::check_source(&text).unwrap_or_else(|d| panic!("{}：{text}", d.msg));
        wye_perms::check(&program).unwrap_or_else(|d| panic!("{}：{text}", d.msg));
        wye_bounds::prove(&mut program).unwrap();
        let worst = wye_bounds::measure_on_this_stack(&program).unwrap_or_else(|d| panic!("{}：{text}", d.msg));
        program.contract.steps = Some(Limit { value: worst.steps, at: Default::default() });
        if worst.bytes > 0 {
            program.contract.bytes = Some(Limit { value: worst.bytes, at: Default::default() });
        }
        let package = pack::encode(&program).unwrap();
        // 用了自己定义的类型：版本 9，特性位里有第 2 位；类型、各种情况、成员的名字都不进包。
        assert!(package.starts_with(b"WYE\0\x09") && package[5] & 4 == 4, "{body}");
        for name in ["Kind", "Token", "Both", "kind"] {
            assert!(!package.windows(name.len()).any(|w| w == name.as_bytes()), "{name}");
        }
        let admitted = chitin::admit(&package).unwrap();
        let ran = run_on_this_stack(&admitted, &Sandbox::default());
        assert!(ran.steps <= admitted.steps(), "{body}");
        let said = match ran.outcome {
            Ok(Finding::Hit(_)) => "命中",
            Ok(Finding::Pass) => "没发现",
            Ok(Finding::Skipped(_)) => "查不了",
            Err(_) => "停了",
        };
        (said, ran.steps)
    };
    let look = |kind: &str| {
        format!(
            "let t = Token {{ kind: {kind}, at: 7 }}; match t.kind {{ Kind::Nil => Finding::skipped(\"x\"), Kind::Num(n) => if n > t.at {{ Finding::hit(\"y\") }} else {{ Finding::pass() }}, Kind::Name(s) => if s.is_empty() {{ Finding::hit(\"y\") }} else {{ Finding::pass() }}, Kind::Both(s, n) => if s == \"a\" && n + t.at == 9 {{ Finding::hit(\"y\") }} else {{ Finding::pass() }} }}"
        )
    };
    // let：语句 1、造 Token 1、造 Kind::Both 1、文字 1、两个数 2、模式 1。match 1、取成员 1、变量 1。
    // 模式：Nil、Num、Name 各试一下 3，Both(s, n) 对上了 3。
    // 那一支：if 1、&& 1；左边：比较 1、变量 1、文字 1、比两段文字 1；右边：比较 1、加 1、变量 1、取成员 1、变量 1、数 1；走进去的那一支 2。
    assert_eq!(go("", &look("Kind::Both(\"a\", 2)")), ("命中", 7 + 3 + 6 + 14));
    // 带一个数的那一种：let 少一个文字，6；模式试 Nil 1、Num(n) 对上 2；那一支：if 1、比较 1、变量 1、取成员 1、变量 1，走进去的 2。
    assert_eq!(go("", &look("Kind::Num(9)")), ("命中", 6 + 3 + 3 + 7));
    assert_eq!(go("", &look("Kind::Num(7)")), ("没发现", 6 + 3 + 3 + 7));
    // 带一段文字的那一种：模式试 Nil、Num 2、Name(s) 对上 2；那一支：if 1、is_empty 1、变量 1，走进去的 2。
    assert_eq!(go("", &look("Kind::Name(\"\")")), ("命中", 6 + 3 + 4 + 5));
    // 不带值的那一种：let 5；模式 Nil 对上 1；那一支：调用 1、文字 1。
    assert_eq!(go("", &look("Kind::Nil")), ("查不了", 5 + 3 + 1 + 2));

    // 放进数组、放进可变的变量再换掉、一个一个走、用带成员名字的模式拆开（成员写的先后随便）、和别的值一起放进元组里 match。
    let walk = "let a = [Token { kind: Kind::Num(1), at: 1 }, Token { kind: Kind::Name(\"乙\"), at: 2 }]; let mut last = a[0]; for t in a { if t.at > last.at { last = t; } } let Token { at: pos, kind: k } = last; match (k, pos) { (Kind::Name(name), 2) if name == \"乙\" => Finding::hit(\"y\"), (Kind::Both(_, _), _) => Finding::skipped(\"x\"), _ => Finding::pass() }";
    assert_eq!(go("", walk).0, "命中");
    assert_eq!(go("", &walk.replace("at: 2 }", "at: 0 }")).0, "没发现");
    // 函数收自己定义的类型、交出自己定义的类型；泛型函数也收。
    let fns = "fn back(t: Token) -> Token { Token { kind: t.kind, at: 0 - t.at } } fn or<T>(found: Option<T>, fallback: T) -> T { match found { Some(x) => x, None => fallback } }";
    let through = "let absent: Option<Token> = None; let t = or(absent, back(Token { kind: Kind::Num(3), at: 5 })); match t { Token { kind: Kind::Num(n), at: pos } if pos == 0 - 5 && n == 3 => Finding::hit(\"y\"), Token { kind: Kind::Name(_), at: _ } => Finding::skipped(\"x\"), Token { kind: Kind::Both(_, _), at: _ } => Finding::skipped(\"x\"), _ => Finding::pass() }";
    assert_eq!(go(fns, through).0, "命中");
    assert_eq!(go(fns, &through.replace("n == 3", "n == 4")).0, "没发现");
}

/// 用了缓冲区的两个探针样例（S24）说的是对的：`doubled_word` 把词收进缓冲区、找连着写了两遍的；
/// `outline` 把缩进的提纲摆成一棵树，节点放在缓冲区里、互相用下标指着。
#[test]
fn words_and_a_tree_are_kept_in_buffers() {
    let load = |name: &str| {
        let text = std::fs::read_to_string(format!("{}/../../examples/probes/{name}.wye", env!("CARGO_MANIFEST_DIR"))).unwrap();
        chitin::check(wye_bounds::check_source(&text, None).unwrap().0).unwrap()
    };
    let found = |word: &str, n: i64| Ok(Datum::Some(Box::new(Datum::Tuple(vec![Datum::Str(word.into()), Datum::Int(n)]))));

    let probe = load("doubled_word");
    assert_eq!(probe.steps(), 2_948_819);
    for (text, want) in [
        ("paris in the\nthe spring", found("the", 3)),
        ("一 二 二 三", found("二", 2)),
        // 隔着好几个空格、隔着空行：空的那几段不是词。
        ("a  a", found("a", 1)),
        ("a\n\n \na", found("a", 1)),
        // 有好几处：给的是头一处。
        ("x x y y", found("x", 1)),
        ("a b a b", Ok(Datum::None)),
        ("the The", Ok(Datum::None)),
        ("", Ok(Datum::None)),
        ("一个词", Ok(Datum::None)),
    ] {
        let (got, steps) = call(&probe, &[text]);
        assert!(got == want && steps <= probe.steps(), "{text}：{got:?}（{steps} 步）");
    }
    // 缓冲区最多放 4096 个词：多出来的不看。前 4096 个是 a b a b …，最后一个是 b；后面再跟一个 b，没有地方放，找不到。
    let many = "a b ".repeat(2048);
    let (got, steps) = call(&probe, &[&format!("{many}b")]);
    println!("4097 个词花了 {steps} 步，上界 {}", probe.steps());
    assert!(got == Ok(Datum::None) && steps <= probe.steps(), "{got:?}（{steps} 步）");
    // 少两个词就放得下：第 4094 个（从 0 数）和它前面那个一样。
    let (got, steps) = call(&probe, &[&format!("{}b", "a b ".repeat(2047))]);
    assert!(got == found("b", 4094) && steps <= probe.steps(), "{got:?}（{steps} 步）");
    assert_eq!(call(&probe, &[&"a".repeat(16 * 1024 + 1)]), (Err(Stop::InputTooLong), 0));

    let probe = load("outline");
    assert_eq!(probe.steps(), 14_662_633);
    let text = "动物\n  哺乳类\n    猫\n    狗\n\n  鸟类\n植物\n  松树\n";
    for (want, said) in [
        ("猫", found("动物", 0)),
        ("哺乳类", found("动物", 2)),
        ("动物", found("动物", 2)),
        ("鸟类", found("动物", 0)),
        ("植物", found("植物", 1)),
        ("松树", found("植物", 0)),
        ("鱼", Ok(Datum::None)),
        ("", Ok(Datum::None)),
    ] {
        let (got, steps) = call(&probe, &[text, want]);
        assert!(got == said && steps <= probe.steps(), "{want}：{got:?}（{steps} 步）");
    }
    // 缩进往回退了好几层的：上一层是往上找到的头一个缩进比它少的。
    assert_eq!(call(&probe, &["a\n  b\n      c\n    d\n e", "d"]).0, found("a", 0));
    assert_eq!(call(&probe, &["a\n  b\n      c\n    d\n e", "b"]).0, found("a", 2));
    assert_eq!(call(&probe, &["a\n  b\n      c\n    d\n e", "e"]).0, found("a", 0));
    // 头一行就缩进着的：它没有上一层，自己就是根。
    assert_eq!(call(&probe, &["  x\ny", "x"]).0, found("x", 0));
    // 缩进 63 个空格的行；64 个就不看了。
    assert_eq!(call(&probe, &[&format!("r\n{}deep", " ".repeat(63)), "deep"]).0, found("r", 0));
    assert_eq!(call(&probe, &[&format!("r\n{}deep", " ".repeat(64)), "r"]).0, Ok(Datum::None));
    // 256 行放得下，257 行放不下。最后一行的上一层是它前面那一行……一直到第一行：一条 64 层深的链。
    let chain: String = (0..64).map(|i| format!("{}n{i}\n", " ".repeat(i))).collect();
    let (got, steps) = call(&probe, &[&chain, "n63"]);
    println!("64 层深的提纲花了 {steps} 步，上界 {}", probe.steps());
    assert!(got == found("n0", 0) && steps <= probe.steps(), "{got:?}（{steps} 步）");
    assert_eq!(call(&probe, &[&chain, "n0"]).0, found("n0", 1));
    let flat = |n: usize| (0..n).map(|i| format!("t{i}\n")).collect::<String>();
    assert_eq!(call(&probe, &[&flat(256), "t255"]).0, found("t255", 0));
    assert_eq!(call(&probe, &[&flat(257), "t0"]).0, Ok(Datum::None));
}

/// 用自己定义的类型的探针样例（S23）：交出来的是「词」或者「为什么切不出来」，不再是编号和一个什么都不说的 None。
#[test]
fn a_probe_gives_its_own_types() {
    let text = std::fs::read_to_string(format!("{}/../../examples/probes/token_or_error.wye", env!("CARGO_MANIFEST_DIR"))).unwrap();
    let probe = chitin::check(wye_bounds::check_source(&text, None).unwrap().0).unwrap();
    assert_eq!(probe.steps(), 393_430);
    // 调用的一方拿到的是「第几种情况、带着什么」：Kind 的四种照定义的先后是 0 到 3；Token 是 struct，只有第 0 种，成员照定义的先后。
    let token = |kind: u32, word: &str, rest: &str| Ok(Datum::Ok(Box::new(Datum::Tuple(vec![Datum::Form(0, vec![Datum::Form(kind, vec![]), Datum::Str(word.into())]), Datum::Str(rest.into())]))));
    let error = |which: u32, with: &[i64]| Ok(Datum::Err(Box::new(Datum::Form(which, with.iter().map(|n| Datum::Int(*n)).collect()))));
    for (line, want) in [
        ("PermitRootLogin no", token(0, "PermitRootLogin", " no")),
        ("  8080;", token(1, "8080", ";")),
        ("\"a b\" c", token(2, "\"a b\"", " c")),
        ("= 1", token(3, "=", " 1")),
        ("", error(0, &[])),
        (" \t ", error(0, &[])),
        // 引号没有合上：带着去掉空白以后这一行有多少字节。
        ("  \"abc", error(1, &[4])),
        // 开头不是 ASCII：带着那个字节（「一」的第一个字节是 0xE4）。
        ("一二", error(2, &[0xe4])),
    ] {
        let (got, steps) = call(&probe, &[line]);
        assert!(got == want && steps <= probe.steps(), "{line}：{got:?}（{steps} 步）");
    }
}

/// 调用自己的函数（S25）：带括号、带优先级的式子，要一层套一层地读。S25 验收的就是这个探针：
/// 四层都过，几丁放行，算出来的数对，真的执行不超过算出来的最坏步数；套到写明的最深一层为止，再深就说太深。
#[test]
fn a_formula_with_brackets_is_read_by_a_function_that_calls_itself() {
    let text = std::fs::read_to_string(format!("{}/../../examples/probes/calc.wye", env!("CARGO_MANIFEST_DIR"))).unwrap();
    let probe = chitin::check(wye_bounds::check_source(&text, None).unwrap().0).unwrap();
    let mut most = 0;
    let mut calc = |line: &str| {
        let (got, steps) = call(&probe, &[line]);
        assert!(steps <= probe.steps(), "{line}：{steps} 步");
        most = most.max(steps);
        match got {
            Ok(Datum::Ok(n)) => match *n {
                Datum::Int(n) => Ok(n),
                other => panic!("{line}：{other:?}"),
            },
            Ok(Datum::Err(e)) => match *e {
                Datum::Form(k, inside) if inside.is_empty() => Err(["Bad", "TooDeep", "TooLong", "TooBig", "DivByZero"][k as usize]),
                other => panic!("{line}：{other:?}"),
            },
            other => panic!("{line}：{other:?}"),
        }
    };
    for (line, want) in [
        ("1 + 2 * (3 - 4)", Ok(-1)),
        ("2*3+4", Ok(10)),
        ("2+3*4", Ok(14)),
        ("10-4-3", Ok(3)),
        ("100/7/2", Ok(7)),
        ("2*(3+4)*5", Ok(70)),
        ("(0-7)/2", Ok(-3)),
        ("(((7)))", Ok(7)),
        ("  42  ", Ok(42)),
        ("( 1 + ( 2 ) ) * 3", Ok(9)),
        ("1000*1000", Ok(1_000_000)),
        ("1000*1000+1", Err("TooBig")),
        ("1000001", Err("TooBig")),
        ("99999999999999999999", Err("TooBig")),
        ("8/(4-4)", Err("DivByZero")),
        ("", Err("Bad")),
        ("   ", Err("Bad")),
        ("1+", Err("Bad")),
        ("(1", Err("Bad")),
        ("1)", Err("Bad")),
        ("()", Err("Bad")),
        ("1 1", Err("Bad")),
        ("1 + * 2", Err("Bad")),
        ("一", Err("Bad")),
    ] {
        assert_eq!(calc(line), want, "{line}");
    }
    // 深度从 64 起，每进一层括号减 1，减到 0 的那一层不再往下读：63 层括号读得了，64 层就是太深。
    let nested = |n: usize| format!("{}1{}", "(".repeat(n), ")".repeat(n));
    assert_eq!(calc(&nested(63)), Ok(1));
    assert_eq!(calc(&nested(64)), Err("TooDeep"));
    assert_eq!(calc(&nested(120)), Err("TooDeep"));
    // 运算符也算一层：右边是一个只收更高一级的式子。但它读完就回来了，所以一长串加法不会越套越深。
    let sum = "1+".repeat(127) + "1";
    assert_eq!((sum.len(), calc(&sum)), (255, Ok(128)));
    // 次数：这一行调用了 128 遍（外面一遍，每个加号一遍），写明的是 256。
    let long = format!("{}{}", "1*".repeat(64), "1+".repeat(63)) + "1";
    assert_eq!((long.len(), calc(&long)), (255, Ok(64)));
    println!("最坏 {} 步，这些式子里最多用了 {most} 步", probe.steps());
    assert_eq!(probe.steps(), 11_958_808);
}

/// 往外面给的缓冲区里写（S26）。S26 验收的就是这个探针：读进一段源程序，把里面的词照固定的格式一个字节一个字节写出去。
/// 写出去的和另外用 Rust 写的一个比，一个字节不差；真的执行不超过算出来的最坏步数。
#[test]
fn a_program_is_cut_into_words_and_written_out_as_bytes() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let probe = chitin::check(wye_bounds::check_source(&std::fs::read_to_string(root.join("probes/tokens.wye")).unwrap(), None).unwrap().0).unwrap();
    assert_eq!((probe.steps(), probe.bytes()), (132_916_274, 1_048_595));
    let mut most = 0;
    let mut cut = |src: &str| {
        let (got, steps) = chitin_run::fill(&probe, &[src], None);
        assert!(steps <= probe.steps(), "{steps} 步");
        most = most.max(steps);
        let (said, outs) = got.unwrap_or_else(|e| panic!("{e:?}"));
        let [Filled::Bytes(bytes)] = &outs[..] else { panic!("{outs:?}") };
        let said = match said {
            Datum::Ok(n) => match *n {
                Datum::Int(n) => Ok(n as usize),
                other => panic!("{other:?}"),
            },
            Datum::Err(e) => match *e {
                Datum::Form(k, inside) => match inside[..] {
                    [Datum::Int(at)] => Err((["BadByte", "Unclosed", "Full"][k as usize], at as usize)),
                    _ => panic!("{inside:?}"),
                },
                other => panic!("{other:?}"),
            },
            other => panic!("{other:?}"),
        };
        (said, String::from_utf8_lossy(bytes).into_owned())
    };
    // 手写的几段：期望是照着样例开头写的格式自己想的。
    for (src, want, out) in [
        ("let x = 42;", Ok(5), "word 0 let\nword 4 x\nmark 6 =\nnumber 8 42\nmark 10 ;\n"),
        ("", Ok(0), ""),
        (" \n\t\r", Ok(0), ""),
        ("a", Ok(1), "word 0 a\n"),
        ("a1_b 1_0", Ok(2), "word 0 a1_b\nnumber 5 1_0\n"),
        ("1a", Ok(2), "number 0 1\nword 1 a\n"),
        ("a// 注释 \"没有合上\nb", Ok(2), "word 0 a\nword 25 b\n"),
        ("a /b", Ok(3), "word 0 a\nmark 2 /\nword 3 b\n"),
        ("/", Ok(1), "mark 0 /\n"),
        ("//", Ok(0), ""),
        (r#""一 \"二" x"#, Ok(2), "text 0 \"一 \\\"二\"\nword 12 x\n"),
        (r#""\\" x"#, Ok(2), "text 0 \"\\\\\"\nword 5 x\n"),
        ("ab 一", Err(("BadByte", 3)), "word 0 ab\n"),
        ("x \"y", Err(("Unclosed", 2)), "word 0 x\ntext 2 \"y"),
        ("a\0", Err(("BadByte", 1)), "word 0 a\n"),
    ] {
        assert_eq!(cut(src), (want, out.to_string()), "{src}");
    }
    // 真的源程序：样例全部拿来切一遍，再把几段接在一起；另外用 Rust 写的那一个（写法不一样：先找出词的两头，再写）说的要一样。
    let mut all = String::new();
    let mut files = 0;
    for dir in ["", "probes", "fixes", "modules"] {
        for entry in std::fs::read_dir(root.join(dir)).unwrap() {
            let path = entry.unwrap().path();
            if path.extension().is_some_and(|e| e == "wye") {
                let text = std::fs::read_to_string(path).unwrap();
                assert_eq!(cut(&text), by_hand(&text));
                all += &text;
                files += 1;
            }
        }
    }
    let mut long = all.repeat(1 + (1 << 16) / all.len());
    long.truncate((0..=1 << 16).rev().find(|n| long.is_char_boundary(*n)).unwrap());
    assert_eq!(cut(&long), by_hand(&long));
    // 写得最多的一种：64K 个标点。一个 1M 的缓冲区还放得下。
    let marks = ";".repeat(1 << 16);
    let (said, out) = cut(&marks);
    assert_eq!((said, out.len()), (Ok(1 << 16), by_hand(&marks).1.len()));
    assert!(out.len() < 1 << 20 && out.len() > 800_000, "{}", out.len());
    println!("切了 {files} 个样例和一段 64K 的；最多用了 {most} 步，最坏 {} 步", probe.steps());
}

/// 切词的样例应该写出什么：另外写的一份。
fn by_hand(src: &str) -> (Result<usize, (&'static str, usize)>, String) {
    let (b, mut at, mut count, mut out) = (src.as_bytes(), 0, 0, Vec::new());
    let run = |from: usize, ok: &dyn Fn(u8) -> bool| from + b[from..].iter().take_while(|c| ok(**c)).count();
    let end = |said, out: Vec<u8>| (said, String::from_utf8_lossy(&out).into_owned());
    while at < b.len() {
        if b[at].is_ascii_whitespace() && b[at] != 0x0c {
            at += 1;
            continue;
        }
        if b[at..].starts_with(b"//") {
            at = run(at, &|c| c != b'\n') + 1;
            continue;
        }
        if !b[at].is_ascii_graphic() {
            return end(Err(("BadByte", at)), out);
        }
        let (kind, to) = match b[at] {
            c if c.is_ascii_alphabetic() || c == b'_' => ("word", run(at, &|c| c.is_ascii_alphanumeric() || c == b'_')),
            c if c.is_ascii_digit() => ("number", run(at, &|c| c.is_ascii_digit() || c == b'_')),
            b'"' => {
                let mut to = at + 1;
                while to < b.len() && b[to] != b'"' {
                    to += if b[to] == b'\\' { 2 } else { 1 };
                }
                if to >= b.len() {
                    out.extend(format!("text {at} ").bytes().chain(b[at..].iter().copied()));
                    return end(Err(("Unclosed", at)), out);
                }
                ("text", to + 1)
            }
            _ => ("mark", at + 1),
        };
        out.extend(format!("{kind} {at} ").bytes().chain(b[at..to].iter().copied()).chain([b'\n']));
        count += 1;
        at = to;
    }
    end(Ok(count), out)
}
