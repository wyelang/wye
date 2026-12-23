//! 模块：一个文件用另一个文件里的函数。
//!
//! 模块只存在于类型检查之前：查完以后，用到的函数接进程序里，后面几层、程序包、节点都不知道有过模块。
//! 所以这里要钉住的是两件事：名字对不上的都拦得住、报在该报的文件里；接出来的和把函数直接写在程序文件里的一样。

use std::path::Path;

use wye_core::pack;
use wye_syntax::{parse, parse_module, Diag, Found, Source, Sources};
use wye_types::{check, check_module, check_source, check_sources};

/// 内存里的几个模块。
fn lib<'a>(files: &'a [(&'a str, &'a str)]) -> impl Fn(&str) -> Option<Found> + Sync + 'a {
    move |name| files.iter().find(|(n, _)| *n == name).map(|(n, text)| Found { file: format!("{n}.wye"), text: text.to_string() })
}

fn with(files: &[(&str, &str)], main: &str) -> Result<wye_core::ir::Program, Diag> {
    check_sources(&mut Sources::new("main.wye", main), &lib(files))
}

const TEXT: &str = "fn first(line: Str) -> Str { match line.split_once(\" \") { Some((a, _)) => a, None => line } }
fn rest(line: Str) -> Str { match line.split_once(\" \") { Some((_, b)) => b, None => \"\" } }
fn second(line: Str) -> Str { first(rest(line)) }
fn unused_here(n: Int) -> Int { n }";

fn names(p: &wye_core::ir::Program) -> Vec<&str> {
    p.funcs.iter().map(|f| f.name.as_str()).collect()
}

/// `tests/mods/bad/*.wye`：第一行是 `// 期望 [文件名:]行:列 文字`，模块在 `tests/mods/lib/` 里。
/// 错在模块里的，期望里写着模块的文件名。行列是对着源文件数的。
#[test]
fn every_bad_case_is_rejected_in_the_right_file_at_the_right_place() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/mods");
    let find = |name: &str| std::fs::read_to_string(dir.join("lib").join(format!("{name}.wye"))).ok().map(|text| Found { file: format!("{name}.wye"), text });
    let mut paths: Vec<_> = std::fs::read_dir(dir.join("bad")).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "wye")).collect();
    paths.sort();
    assert!(paths.len() >= 21, "only {} bad cases found", paths.len());
    let mut wrong = Vec::new();
    for path in &paths {
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        let text = std::fs::read_to_string(path).unwrap();
        let header = text.lines().next().unwrap_or("");
        let mut parts = header.strip_prefix("// 期望 ").unwrap_or_else(|| panic!("{name}: first line must be `// 期望 [文件名:]行:列 文字`")).splitn(2, ' ');
        let (want_pos, want_text) = (parts.next().unwrap(), parts.next().unwrap_or("").trim());
        let want_pos = if want_pos.contains(".wye:") { want_pos.to_string() } else { format!("{name}:{want_pos}") };
        // 程序自己语法上必须是通的：这些用例考的不是它的语法。
        parse(&text).unwrap_or_else(|d| panic!("{name} 应该语法通过：\n{}", d.render(&Source::new(&text), &name)));
        let mut sources = Sources::new(name.as_str(), text.as_str());
        match check_sources(&mut sources, &find) {
            Ok(_) => wrong.push(format!("{name}: 应该被拒，却通过了")),
            Err(diag) => {
                let (file, pos) = sources.pos(diag.span.start);
                let got_pos = format!("{}:{}:{}", file.name, pos.line, pos.col);
                let said = format!("{}\n{}", diag.msg, diag.hint.as_deref().unwrap_or(""));
                if got_pos != want_pos || !said.contains(want_text) {
                    wrong.push(format!("{name}: 期望 {want_pos}「{want_text}」，实际 {got_pos}「{}」", said.replace('\n', " / ")));
                }
                // 印出来的是出错的那个文件的那一行。
                let shown = diag.render_in(&sources);
                let line = file.text.lines().nth(pos.line as usize - 1).unwrap_or("");
                assert!(shown.contains(&format!("--> {got_pos}")) && shown.contains(line) && shown.contains('^'), "{shown}");
            }
        }
    }
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
}

/// 模块目录里那几个没毛病的，单独查也过得了；有毛病的那几个单独查也是同一个错。
#[test]
fn the_modules_used_by_the_bad_cases_are_what_they_claim() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/mods/lib");
    let find = |name: &str| std::fs::read_to_string(dir.join(format!("{name}.wye"))).ok().map(|text| Found { file: format!("{name}.wye"), text });
    let alone = |name: &str| {
        let text = find(name).unwrap().text;
        let module = parse_module(name, &text).map_err(|d| d.msg)?;
        let mut sources = Sources::new(format!("{name}.wye"), text);
        let others = wye_syntax::modules::load(&module.uses, &mut sources, &find).map_err(|d| d.msg)?;
        check_module(&module, &others).map(|funcs| funcs.iter().map(|f| f.name.clone()).collect::<Vec<_>>()).map_err(|d| d.msg)
    };
    // 被调用的排在前面；名字前面带着模块名。
    assert_eq!(alone("text").unwrap(), ["text::field", "text::key_value", "text::has_option"]);
    assert_eq!(alone("mount").unwrap(), ["text::has_option", "mount::hardened"]);
    assert_eq!(alone("relay").unwrap(), ["text::field", "relay::second"]);
    assert_eq!(alone("twin").unwrap(), ["twin::field"]);
    assert_eq!(alone("wrong_type").unwrap_err(), "return 后面要的是 Int，这里是 Str");
    assert_eq!(alone("idle").unwrap_err(), "引入了 `has_option`，却没有用到");
    assert_eq!(alone("selfish").unwrap_err(), "模块 `selfish` 不用引入自己");
    assert_eq!(alone("private").unwrap_err(), "没有 `helper` 这个函数");
    assert!(alone("concludes").unwrap_err().contains("函数交不出 Finding"));
    assert!(alone("syntax_error").is_err());
    // 两个模块互相引入、函数绕着圈调用：从哪一个查起都拦得住。
    assert!(alone("loop_a").unwrap_err().contains("绕了一圈又调用了自己"));
    assert!(alone("loop_b").unwrap_err().contains("绕了一圈又调用了自己"));
}

#[test]
fn only_the_functions_a_program_uses_are_linked_in() {
    let main = "use text::{second};
check t() -> Finding total { if second(\"a b c\") == own(\"b\") { } Finding::pass() }
fn own(s: Str) -> Str { s.trim() }";
    let program = with(&[("text", TEXT)], main).unwrap();
    // 被调用的在前。程序自己的函数还叫原来的名字，模块里的带着模块名；`unused_here` 没有人用，不带。
    assert_eq!(names(&program), ["own", "text::first", "text::rest", "text::second"]);
    assert_eq!(program.version(), 1);
    // 和把这三个函数直接写在程序文件里是同一个程序：打出来的包一字不差。
    let flat = check_source(
        "check t() -> Finding total { if second(\"a b c\") == own(\"b\") { } Finding::pass() }
fn own(s: Str) -> Str { s.trim() }
fn first(line: Str) -> Str { match line.split_once(\" \") { Some((a, _)) => a, None => line } }
fn rest(line: Str) -> Str { match line.split_once(\" \") { Some((_, b)) => b, None => \"\" } }
fn second(line: Str) -> Str { first(rest(line)) }",
    )
    .unwrap();
    assert_eq!(names(&flat), ["own", "first", "rest", "second"]);
    assert_eq!(pack::encode(&program).unwrap(), pack::encode(&flat).unwrap());
    // 没用到的函数不带，可是也要查得过：模块是坏的，用它的程序就不算好的。
    let broken = TEXT.replace("fn unused_here(n: Int) -> Int { n }", "fn unused_here(n: Int) -> Int { n.trim() }");
    assert!(with(&[("text", &broken)], main).unwrap_err().msg.contains("Int 没有 `.trim()` 这个方法"));
    // 模块里的函数不用都被调用到；程序自己的还是要。
    let idle = main.replace("== own(\"b\")", "== \"b\"");
    assert_eq!(with(&[("text", TEXT)], &idle).unwrap_err().msg, "函数 `own` 没有被调用过");
}

#[test]
fn every_file_has_its_own_names() {
    // 程序自己有一个 `first`，模块里也有一个：没有引入模块的那一个，就不打架；各调各的。
    let main = "use text::{second};
check t() -> Finding total { if second(\"a b\") == first(\"b\") { } Finding::pass() }
fn first(s: Str) -> Str { s.trim() }";
    let program = with(&[("text", TEXT)], main).unwrap();
    assert_eq!(names(&program), ["first", "text::first", "text::rest", "text::second"]);
    let shown = wye_core::print::program(&program).compact();
    // 变量表：own 的 s，first 的 line、a，rest 的 line、b，second 的 line 是 $5。
    // second 调用的是模块里的 first（#1），程序体调用的是自己的（#0）。
    assert!(shown.contains("(fn #3 text::second (params $5) Str (block Str (value (invoke #1 (invoke #2 $5)))))"), "{shown}");
    assert!(shown.contains("(== (invoke #3 \"a b\") (invoke #0 \"b\"))"), "{shown}");
    // 模块里看不到程序的函数，也看不到别的模块里没引入的。
    let peeking = [("a", "fn f() -> Int { g() }"), ("b", "fn g() -> Int { 1 }")];
    let d = with(&peeking, "use a::{f}; use b::{g}; check t() -> Finding total { if f() == g() { } Finding::pass() }").unwrap_err();
    assert!(d.msg == "没有 `g` 这个函数" && d.hint.as_deref().is_some_and(|h| h.contains("use b::{g};")), "{} / {:?}", d.msg, d.hint);
    // 同一个函数，两个文件各引入一次：还是一个。
    let shared = [("a", "use c::{one}; fn f() -> Int { one() }"), ("b", "use c::{one}; fn g() -> Int { one() }"), ("c", "fn one() -> Int { 1 }")];
    let program = with(&shared, "use a::{f}; use b::{g}; use c::{one}; check t() -> Finding total { if f() + g() == one() { } Finding::pass() }").unwrap();
    assert_eq!(names(&program), ["c::one", "a::f", "b::g"]);
}

#[test]
fn modules_may_use_each_other_but_functions_may_not_go_round() {
    // a 用 b 的，b 又用 a 的：函数没有绕圈，就没有问题。
    let fine = [("a", "use b::{g}; fn f() -> Int { 1 } fn h() -> Int { g() }"), ("b", "use a::{f}; fn g() -> Int { f() }")];
    let program = with(&fine, "use a::{h}; check t() -> Finding total { if h() > 0 { } Finding::pass() }").unwrap();
    assert_eq!(names(&program), ["a::f", "b::g", "a::h"]);
    // 函数绕了圈，不管程序用没用到那一圈，都拦。
    let round = [("a", "use b::{g}; fn f() -> Int { g() } fn ok() -> Int { 1 }"), ("b", "use a::{f}; fn g() -> Int { f() }")];
    let d = with(&round, "use a::{ok}; check t() -> Finding total { if ok() > 0 { } Finding::pass() }").unwrap_err();
    assert_eq!(d.msg, "函数 `a::f` 绕了一圈又调用了自己（经过 `b::g`）");
}

#[test]
fn a_program_with_its_imports_has_at_most_32_functions() {
    // 模块里 32 个函数连成一串：f31 调用 f30 …… 一直到 f0。
    let chain: String = std::iter::once("fn f0() -> Int { 1 }\n".to_string()).chain((1..32).map(|k| format!("fn f{k}() -> Int {{ f{}() }}\n", k - 1))).collect();
    let files = [("m", chain.as_str())];
    let program = with(&files, "use m::{f31}; check t() -> Finding total { if f31() > 0 { } Finding::pass() }").unwrap();
    assert_eq!(program.funcs.len(), 32);
    // 只引入 f3：带进来的是 f0 到 f3 这 4 个。
    assert_eq!(names(&with(&files, "use m::{f3}; check t() -> Finding total { if f3() > 0 { } Finding::pass() }").unwrap()), ["m::f0", "m::f1", "m::f2", "m::f3"]);
    // 再加上自己的一个，就是 33 个。报在检查的名字上：不是哪一行写错了，是整个程序太大。
    let main = "use m::{f31}; check t() -> Finding total { if f31() > own() { } Finding::pass() } fn own() -> Int { 1 }";
    let d = with(&files, main).unwrap_err();
    assert_eq!(d.msg, "这个程序连同引入的一共用到 33 个函数，最多 32 个");
    assert_eq!(&main[d.span.start as usize..d.span.end as usize], "t");
    // 两个模块各 32 个、各用一点，没有问题：上限数的是用到的。
    let files = [("m", chain.as_str()), ("n", chain.as_str())];
    let program = with(&files, "use m::{f15}; use n::{f15}; check t() -> Finding total { if f15() > 0 { } Finding::pass() }");
    assert_eq!(program.unwrap_err().msg, "已经从另一个模块引入了一个 `f15`");
    let files = [("m", chain.as_str()), ("n", "use m::{f15}; fn g() -> Int { f15() }")];
    let program = with(&files, "use m::{f14}; use n::{g}; check t() -> Finding total { if f14() > g() { } Finding::pass() }").unwrap();
    assert_eq!(program.funcs.len(), 17);
}

#[test]
fn without_modules_a_use_is_an_error_that_says_what_to_do() {
    // `check` 和 `check_source` 是没有模块可用的入口（Spine 的孵化池走的就是它）。
    let main = "use text::{second}; check t() -> Finding total { if second(\"a b\") == \"b\" { } Finding::pass() }";
    for d in [check_source(main).unwrap_err(), check(&parse(main).unwrap()).unwrap_err()] {
        assert_eq!(d.msg, "找不到模块 `text`");
        assert!(d.hint.as_deref().is_some_and(|h| h.contains("这里没有模块可用") && h.contains("直接写在这个文件里")), "{:?}", d.hint);
    }
    // 有模块可用、只是没有这一个的时候，说的是文件该放在哪。
    let d = with(&[], main).unwrap_err();
    assert!(d.msg == "找不到模块 `text`" && d.hint.as_deref().is_some_and(|h| h.contains("text.wye")), "{:?}", d.hint);
    // 不带 use 的程序，两个入口给出的一样。
    let plain = "check t() -> Finding total { if own() > 0 { } Finding::pass() } fn own() -> Int { 1 }";
    assert_eq!(pack::encode(&with(&[("text", TEXT)], plain).unwrap()), pack::encode(&check_source(plain).unwrap()));
}

#[test]
fn a_module_on_its_own() {
    let alone = |text: &str, others: &[(&str, &str)]| {
        let module = parse_module("m", text).unwrap();
        let mut sources = Sources::new("m.wye", text);
        let loaded = wye_syntax::modules::load(&module.uses, &mut sources, &lib(others)).unwrap();
        check_module(&module, &loaded).map(|funcs| funcs.iter().map(|f| f.name.clone()).collect::<Vec<_>>()).map_err(|d| d.msg)
    };
    // 模块里的函数不用被调用到。
    assert_eq!(alone("fn a() -> Int { 1 } fn b() -> Int { 2 }", &[]).unwrap(), ["m::a", "m::b"]);
    assert_eq!(alone("fn a() -> Int { b() } fn b() -> Int { 2 }", &[]).unwrap(), ["m::b", "m::a"]);
    // 它引入的模块里，用到的带上。second 是 first(rest(…))：先算的是里面的 rest。
    assert_eq!(alone("use text::{second}; fn a(s: Str) -> Str { second(s) }", &[("text", TEXT)]).unwrap(), ["text::rest", "text::first", "text::second", "m::a"]);
    assert_eq!(alone("fn a() -> Int { a() }", &[]).unwrap_err(), "函数 `m::a` 调用了自己");
    assert_eq!(alone("use text::{second}; fn a() -> Int { 1 }", &[("text", TEXT)]).unwrap_err(), "引入了 `second`，却没有用到");
    assert_eq!(alone("use gone::{x}; fn a() -> Int { x() }", &[]).unwrap_err(), "找不到模块 `gone`");
    // 它引入的模块又引入了它：读进来的那一份不算，就是眼前这一个。
    assert_eq!(alone("use n::{g}; fn f() -> Int { 1 } fn h() -> Int { g() }", &[("n", "use m::{f}; fn g() -> Int { f() }"), ("m", "fn f() -> Int { 1 } fn stale() -> Int { 2 }")]).unwrap(), ["m::f", "n::g", "m::h"]);
    // 一个模块自己最多 32 个函数（和程序文件一样）。
    let many: String = (0..33).map(|k| format!("fn f{k}() -> Int {{ {k} }}\n")).collect();
    assert_eq!(alone(&many, &[]).unwrap_err(), "一个文件最多 32 个函数");
}
