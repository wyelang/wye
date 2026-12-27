//! 模块到了这一层已经看不见了：引入的函数接进了程序里，步数照每一处调用给的值来算，和写在程序文件里的一样。
//! 这里钉住的是边上的几件事：样例、报错指到哪个文件、最深的情况栈够不够。

use std::path::{Path, PathBuf};

use wye_bounds::{check_source, check_sources};
use wye_perms::Policy;
use wye_syntax::ast::Parsed;
use wye_syntax::stack::{with_stack, STACK};
use wye_syntax::{Found, Sources};

fn dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples")
}

/// 命令行的找法：同一个目录下的 `名字.wye`。
fn beside(dir: PathBuf) -> impl Fn(&str) -> Option<Found> + Sync {
    move |name| std::fs::read_to_string(dir.join(format!("{name}.wye"))).ok().map(|text| Found { file: format!("{name}.wye"), text })
}

/// `examples/modules/`：两个模块、两项用到它们的检查。最坏情况钉在这里，防止悄悄变化；
/// 第一个数和 `examples/14_tmp_mount_options.wye` 的是同一个（那是同一项检查，函数写在自己文件里）。
#[test]
fn the_module_examples_pass_all_four_layers_and_the_sample_policy() {
    let policy = Policy::parse(&std::fs::read_to_string(dir().join("sample.policy")).unwrap()).unwrap();
    let find = beside(dir().join("modules"));
    let mut paths: Vec<_> = std::fs::read_dir(dir().join("modules")).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "wye")).collect();
    paths.sort();
    let mut seen = Vec::new();
    for path in &paths {
        let stem = path.file_stem().unwrap().to_string_lossy().into_owned();
        let text = std::fs::read_to_string(path).unwrap();
        let mut sources = Sources::new(format!("{stem}.wye"), text.as_str());
        match wye_syntax::parse_any(&stem, &text).unwrap_or_else(|d| panic!("{}", d.render_in(&sources))) {
            Parsed::Program(_) => {
                let (program, card, bounds) = check_sources(&mut sources, &find, Some(&policy)).unwrap_or_else(|d| panic!("{}", d.render_in(&sources)));
                // 预算是照最坏情况往上取整的：够用，也没有宽出一倍去。
                assert!(bounds.steps() <= bounds.budget_steps() && bounds.budget_steps() < bounds.steps() * 2, "{stem}");
                assert_eq!(Some(bounds.bytes()), bounds.budget_bytes(), "{stem}");
                // 卡片上没有模块：写的是这项检查能碰什么、会说什么、最坏花多少。
                let line = wye_bounds::line(&card, &bounds);
                assert!(!line.contains("text") && !line.contains("::"), "{line}");
                seen.push(format!("check {} {} {} {}", program.name, program.funcs.len(), bounds.steps(), bounds.bytes()));
            }
            Parsed::Module(module) => {
                assert!(wye_syntax::modules::is_name(&module.name));
                let others = wye_syntax::modules::load(&module.uses, &mut sources, &find).unwrap();
                let funcs = wye_types::check_module(&module, &others).unwrap_or_else(|d| panic!("{}", d.render_in(&sources)));
                wye_perms::functions(&funcs).unwrap();
                // 带契约的函数不用等人调用，在这里就单独核对；不带契约的不在这张表里。
                let shell = wye_types::module_program(&module, &others).unwrap();
                let alone = wye_bounds::functions(&shell).unwrap_or_else(|d| panic!("{}", d.render_in(&sources)));
                assert_eq!(alone.len(), funcs.iter().filter(|f| f.contract.is_some()).count(), "{stem}");
                let alone: String = alone.iter().map(|(name, steps)| format!(" {name}={steps}")).collect();
                seen.push(format!("module {} {}{alone}", module.name, module.funcs.len()));
            }
        }
    }
    assert_eq!(
        seen,
        [
            "module group 1",
            "module login_defs 2 login_defs::field=1606693 login_defs::days=1607243",
            "module mount 1",
            "check password_warn_age 2 8274707 32768",
            "check privileged_group_members 1 7418049 65536",
            "module text 3",
            "check tmp_mount_options 3 6690890 16384",
            "check weak_password_hash 2 7747291 32768"
        ]
    );
    // 和不用模块的那一份是同一个数。
    let flat = std::fs::read_to_string(dir().join("14_tmp_mount_options.wye")).unwrap();
    assert_eq!(check_source(&flat, None).unwrap().2.steps(), 6_690_890);
    let flat = std::fs::read_to_string(dir().join("15_password_warn_age.wye")).unwrap();
    assert_eq!(check_source(&flat, None).unwrap().2.steps(), 8_274_707);
    // 类型从模块里引入的也一样。
    let flat = std::fs::read_to_string(dir().join("21_privileged_group_members.wye")).unwrap();
    assert_eq!(check_source(&flat, None).unwrap().2.steps(), 7_418_049);
}

/// 带契约的函数单独核对出来的数：照契约里最坏的情况调用一次。步数是对着价目表手算的。
#[test]
fn a_contracted_function_has_a_worst_case_of_its_own() {
    let text = "fn count(n: Int) -> Int requires n >= 0 && n <= 10 { let mut s = 0; for _ in 0..n { s += 1; } s }
        fn same(a: Str max 1K, b: Str max 64) -> Bool { a == b }
        fn both(a: Str max 1K) -> Bool { same(a, \"yes\") && count(3) > 0 }
        fn open(n: Int) -> Int { n + n }";
    let Parsed::Module(module) = wye_syntax::parse_any("m", text).unwrap() else { panic!("不是模块") };
    let shell = wye_types::module_program(&module, &[]).unwrap();
    let alone = wye_bounds::functions(&shell).unwrap();
    let grains = |g: u64| g.div_ceil(64);
    assert_eq!(
        alone,
        [
            // let 3 + for 的头 3 + 十圈各 6 + 最后的 s 1。
            ("m::count".to_string(), 7 + 6 * 10),
            // 比较 1 + 两个变量 2；比的时候扫 63 粒，外加两段文字顶到头的长度。
            ("m::same".to_string(), grains(3 * 64 + 63 + 1024 + 64)),
            // && 1；左边：调用 1 + 两个参数 2 + same 的 3 步 63 粒，a 顶到 1K，另一段是 3 个字节；
            // 右边：比较 1 + 调用 1 + 参数 1 + count 的 67 步 + 数字 1。
            ("m::both".to_string(), grains((1 + 3 + 3) * 64 + 63 + 1024 + 3 + (4 + 67) * 64)),
        ]
    );
    // 放在一个程序里也是这几个数（名字前面没有模块名）；程序体花多少是另一回事。
    let program = format!("{text} check t() -> Finding budget steps 1000 total {{ if both(\"x\") && open(1) > 0 {{ }} Finding::pass() }}");
    let core = wye_types::check_source(&program).unwrap();
    let inside: Vec<(String, u64)> = wye_bounds::functions(&core).unwrap();
    assert_eq!(inside.iter().map(|(name, steps)| (format!("m::{name}"), *steps)).collect::<Vec<_>>(), alone);
    // 单独核对过不了的，在这里就报出来，不用等到有人调用。
    let Parsed::Module(bad) = wye_syntax::parse_any("m", "fn count(n: Int) -> Int ensures result >= 0 { let mut s = 0; for _ in 0..n { s += 1; } s }").unwrap() else { panic!("不是模块") };
    let d = wye_bounds::functions(&wye_types::module_program(&bad, &[]).unwrap()).unwrap_err();
    assert!(d.msg.contains("算不出来") && d.via.is_none(), "{}", d.msg);
}

const SHARE: &str = "fn share(total: Int, parts: Int) -> Int {\n    total / parts\n}\n";
const MAIN: &str = "use m::{share};
check t() -> Finding reads \"/etc/x\" budget steps 100_000, bytes 1K total {
    let Ok(text) = fs::read(\"/etc/x\", max: 1K) else { return Finding::skipped(\"读不了\"); };
    let Some(n) = text.trim().parse_int() else { return Finding::skipped(\"不是数字\"); };
    if share(100, n) > 0 { }
    Finding::pass()
}
";

/// 错在模块里的函数里：指着模块里的那一行，再说是程序里的哪一次调用。
#[test]
fn an_error_inside_an_imported_function_shows_both_files() {
    let lib = |name: &str| (name == "m").then(|| Found { file: "lib/m.wye".into(), text: SHARE.into() });
    let mut sources = Sources::new("t.wye", MAIN);
    let d = check_sources(&mut sources, &lib, None).unwrap_err();
    assert!(d.msg.contains("除数可能是 0"), "{}", d.msg);
    // 模块排在程序后面，中间空一格。
    let base = MAIN.len() + 1;
    assert_eq!(d.span.start as usize, base + SHARE.find("parts\n").unwrap());
    assert_eq!(d.via.map(|call| call.start as usize), MAIN.find("share(100, n)"));
    let shown = d.render_in(&sources);
    let lines: Vec<&str> = shown.lines().collect();
    assert_eq!(lines[1], "  --> lib/m.wye:2:13", "{shown}");
    assert_eq!(lines[3], " 2 |     total / parts");
    assert_eq!(lines[4], "   |             ^^^^^");
    assert!(lines.last().unwrap().ends_with("这一次是 t.wye:5:8 的调用"), "{shown}");
    // 和函数写在程序文件里时是同一个错。
    let flat = format!("{SHARE}{}", MAIN.replace("use m::{share};\n", ""));
    let same = check_source(&flat, None).unwrap_err();
    assert_eq!((same.msg, same.hint), (d.msg, d.hint));
    // 调用之前限住了，两种写法都过，步数一样。
    let guarded = MAIN.replace("if share(100, n)", "if n < 1 || n > 1000 { return Finding::skipped(\"太大\"); }\n    if share(100, n)");
    let apart = check_sources(&mut Sources::new("t.wye", guarded.as_str()), &lib, None).unwrap().2;
    let together = check_source(&format!("{SHARE}{}", guarded.replace("use m::{share};\n", "")), None).unwrap().2;
    assert_eq!(apart.steps(), together.steps());
    // 预算不够：报在程序的契约上，模块没有预算。
    let tight = guarded.replace("steps 100_000", "steps 10");
    let mut sources = Sources::new("t.wye", tight.as_str());
    let d = check_sources(&mut sources, &lib, None).unwrap_err();
    assert!(d.msg.ends_with("契约只给了 10 步") && sources.in_main(d.span.start), "{}", d.msg);
}

/// 栈的账：读进来的模块最多 16 个，每个最多 32 个函数；排先后时是顺着调用一层一层往下走的。
/// 五百多个函数连成一串，在四分之一大小的栈上也走得完。栈不够的话，这里是进程直接崩掉。
#[test]
fn the_longest_chain_of_imported_functions_fits_in_a_quarter_of_the_stack() {
    // 模块 i 里是一串函数，一个调用下一个，最后一个调用模块 i+1 的头一个；最后一个模块的最后一个函数交出 1。
    // 名字里带着模块的编号：引入的和自己定义的不许同名。模块 0 少一个，让给 `leaf`。
    let lib = |name: &str| {
        let i: usize = name.strip_prefix('m')?.parse().ok().filter(|i| *i < 16)?;
        let count = if i == 0 { 31 } else { 32 };
        let mut text = if i < 15 { format!("use m{}::{{c0_{}}};\n", i + 1, i + 1) } else { String::new() };
        for k in 0..count {
            let next = match (i, k + 1 == count) {
                (15, true) => "1".to_string(),
                (_, true) => format!("c0_{}()", i + 1),
                _ => format!("c{}_{i}()", k + 1),
            };
            text += &format!("fn c{k}_{i}() -> Int {{ {next} }}\n");
        }
        if i == 0 {
            text += "fn leaf() -> Int { 1 }\n";
        }
        Some(Found { file: format!("{name}.wye"), text })
    };
    // 程序只用了一个什么都不调用的函数：十六个模块都读进来，整串都要排一遍先后，接进程序的只有一个。
    // 语句、if、比较、调用、函数体里的 1、数字 0 各一步，最后的结论一步。
    let main = "use m0::{leaf};\ncheck t() -> Finding budget steps 100 total { if leaf() > 0 { } Finding::pass() }";
    let run = |stack: usize| {
        with_stack(stack, || {
            let mut sources = Sources::new("t.wye", main);
            let outcome = check_sources(&mut sources, &lib, None).map(|(program, _, bounds)| (program.funcs.len(), bounds.steps())).map_err(|d| d.render_in(&sources));
            Ok((outcome, sources.files().len()))
        })
        .unwrap()
    };
    let small = run(STACK / 4);
    assert_eq!(small, run(STACK));
    assert_eq!(small, (Ok((1, 7)), 17), "{small:?}");
    // 引入那一串的头一个：一路带进来 511 个函数，超过了一个程序最多 32 个的上限。
    let main = "use m0::{c0_0};\ncheck t() -> Finding budget steps 100 total { if c0_0() > 0 { } Finding::pass() }";
    let d = with_stack(STACK / 4, || Ok(check_sources(&mut Sources::new("t.wye", main), &lib, None).unwrap_err())).unwrap();
    assert_eq!(d.msg, "这个程序连同引入的一共用到 511 个函数，最多 32 个");
}
