//! 命令行本身：退出码、哪一层拒的、给程序读的 JSON，以及真的用主线程那点栈跑最深的程序。

use std::path::{Path, PathBuf};
use std::process::Command;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// 跑一次 `wye`，返回（退出码，标准输出，标准错误）。
fn wye(args: &[&str]) -> (i32, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_wye")).args(args).current_dir(root()).output().unwrap();
    // 崩掉的进程没有正常的退出码（Windows 上栈溢出是 0xC00000FD）：这里一律算 -1。
    let code = out.status.code().filter(|c| (0..=2).contains(c)).unwrap_or(-1);
    (code, String::from_utf8(out.stdout).unwrap(), String::from_utf8(out.stderr).unwrap())
}

fn scratch(name: &str, text: &[u8]) -> String {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::write(&path, text).unwrap();
    path.to_string_lossy().into_owned()
}

#[test]
fn the_examples_pass_all_four_layers() {
    let (code, out, err) = wye(&["check", "examples"]);
    assert_eq!((code, err.as_str()), (0, ""), "{out}");
    assert_eq!(out.matches("通过（语法、类型、权限、预算）").count(), 21, "{out}");
    // 靠变量之间的关系算出来的地方，说一声；别的样例没有这句话。
    assert_eq!(out.matches("带着 1 条理由：有的地方是靠变量之间的关系算出来的，节点上的几丁会照着理由再核对一遍").count(), 2, "{out}");
    assert_eq!(out.matches("靠变量之间的关系").count(), 2, "{out}");
    // 循环里改着的数靠不变式才说得清的，也说一声，说的是另一句。
    assert_eq!(out.matches("带着 3 条理由、1 条循环不变式：有的地方是靠循环里一直成立的关系算出来的，节点上的几丁会照着再核对一遍").count(), 1, "{out}");
    assert_eq!(out.matches("带着 ").count(), 3, "{out}");
    assert!(out.contains("check ssh_password_login　读 /etc/ssh/sshd_config；3 种结论；最坏 5,615,718 步（预算 6,000,000）；读进 256 KB（预算 256 KB）；一定终止"), "{out}");

    let (code, out, _) = wye(&["check", "--policy", "examples/sample.policy", "examples"]);
    assert_eq!(code, 0);
    assert_eq!(out.matches("通过（语法、类型、权限、预算、示例的政策）").count(), 21, "{out}");

    let (code, out, _) = wye(&["check", "--card", "examples/07_ssh_password_login.wye"]);
    assert_eq!(code, 0);
    for line in ["  能碰的东西（已核对：程序用到的就是这些，不多不少）", "    读内容：/etc/ssh/sshd_config", "    命中：sshd 允许密码登录", "  上限（已核对：最坏情况也不会超过）", "    步数：最坏 5,615,718 步，预算 6,000,000 步", "    内存：最多读进 256 KB 文件内容，预算 256 KB"] {
        assert!(out.lines().any(|l| l == line), "少了一行「{line}」：\n{out}");
    }

    let (code, out, _) = wye(&["parse", "examples"]);
    assert_eq!((code, out.matches("语法通过").count()), (0, 21));
    assert!(out.contains("只看了语法，没有核对"));
}

#[test]
fn a_rejection_names_the_layer() {
    let cases = [
        ("crates/wye-syntax/tests/bad/path_twice.wye", None, "syntax"),
        ("crates/wye-types/tests/bad/net_post.wye", None, "types"),
        ("crates/wye-perms/tests/bad/undeclared_read.wye", None, "perms"),
        ("crates/wye-bounds/tests/bad/steps_too_small.wye", None, "bounds"),
        ("crates/wye-perms/tests/policy/proc_environ.wye", Some("examples/sample.policy"), "policy"),
    ];
    for (file, policy, layer) in cases {
        let mut args = vec!["check", "--json"];
        if let Some(policy) = policy {
            args.extend(["--policy", policy]);
        }
        args.push(file);
        let (code, out, err) = wye(&args);
        assert_eq!((code, err.as_str()), (1, ""), "{file}");
        assert_eq!(out.lines().count(), 1, "{file}");
        assert!(out.contains(&format!("\"ok\":false,\"layer\":\"{layer}\",\"error\":{{\"line\":")), "{file}: {out}");
        // 给人看的时候，报错走标准错误，带着文件名和位置。
        let (code, out, err) = wye(&args.iter().copied().filter(|a| *a != "--json").collect::<Vec<_>>());
        assert_eq!((code, out.as_str()), (1, ""), "{file}");
        assert!(err.starts_with("错误：") && err.contains(&format!("--> {file}:")), "{file}: {err}");
    }
    // 政策管的是契约：没给政策时，这个读 /proc 的程序四层都能过——语言不知道哪个文件不该看。
    let (code, out, _) = wye(&["check", "--json", "crates/wye-perms/tests/policy/proc_environ.wye"]);
    assert_eq!(code, 0);
    assert!(out.contains("\"ok\":true") && out.contains("\"passed\":[\"syntax\",\"types\",\"perms\",\"bounds\"],\"worst\":{\"steps\":") && out.contains("\"card\":\"检查 "), "{out}");
    // 错在函数里时，除了错在哪，还说是照着哪一次调用算出来的。第 3 行第 13 列是那个除数，第 8 行第 8 列是调用。
    let file = "crates/wye-bounds/tests/bad/fn_divide.wye";
    let (_, out, _) = wye(&["check", "--json", file]);
    assert!(out.contains("\"layer\":\"bounds\",\"error\":{\"line\":3,\"col\":13,") && out.trim_end().ends_with(",\"via\":{\"line\":8,\"col\":8}}}"), "{out}");
    let (_, _, err) = wye(&["check", file]);
    assert!(err.contains(&format!("这一次是 {file}:8:8 的调用")), "{err}");
    // 有一个文件没过，整体就是 1；别的文件照样检查完。
    let (code, out, err) = wye(&["check", "examples/01_file_exists.wye", "crates/wye-perms/tests/bad/undeclared_read.wye", "examples/02_file_contains.wye"]);
    assert_eq!((code, out.matches("通过").count()), (1, 2), "{out}{err}");
}

#[test]
fn bad_usage_is_exit_code_two() {
    for args in [&[][..], &["check"], &["check", "--nope", "examples"], &["check", "--policy"], &["check", "--policy", "no-such-file", "examples"], &["parse", "--card", "examples"], &["check", "crates"]] {
        let (code, out, err) = wye(args);
        assert_eq!((code, out.as_str()), (2, ""), "{args:?}: {err}");
        assert!(!err.is_empty());
    }
    let bad_policy = scratch("bad.policy", "reads /etc/../\n".as_bytes());
    let (code, _, err) = wye(&["check", "--policy", &bad_policy, "examples"]);
    assert!(code == 2 && err.contains("政策第 1 行"), "{err}");
    // 读不了的文件是 1，不是崩。
    let (code, _, err) = wye(&["check", "no-such-file.wye"]);
    assert!(code == 1 && err.contains("读不了"), "{err}");
    let not_text = scratch("not-text.wye", &[0xff, 0xfe, 0x00, 0x41]);
    let (code, _, err) = wye(&["check", &not_text]);
    assert!(code == 1 && err.contains("不是 UTF-8"), "{err}");
    assert_eq!(wye(&["--version"]).0, 0);
    assert!(wye(&["--help"]).1.contains("wye build"));
}

/// 真的从主线程进来（Windows 上只有 1 MB 栈）跑嵌套到上限的程序：只能是通过或报错。
#[test]
fn the_real_binary_survives_the_deepest_nesting() {
    let pass = "Finding::pass()";
    let programs = [
        ("parens", format!("let a = {}1{}; if a > 0 {{ }} {pass}", "(".repeat(62), ")".repeat(62)), 0),
        ("some", format!("let a = {0}1{1}; match a {{ {0}_{1} => {pass}, _ => {pass} }}", "Some(".repeat(61), ")".repeat(61)), 0),
        ("gap", format!("let a = {0}1{1}; match a {{ {0}1{1} => {pass} }}", "Some(".repeat(61), ")".repeat(61)), 1),
        ("too-deep", format!("let a = {}1{}; if a > 0 {{ }} {pass}", "(".repeat(5000), ")".repeat(5000)), 1),
        ("unclosed", format!("let a = {}", "(".repeat(60_000)), 1),
    ];
    for (name, body, want) in programs {
        let file = scratch(&format!("deep-{name}.wye"), format!("check t() -> Finding budget steps 1000 total {{ {body} }}").as_bytes());
        for args in [&["check"][..], &["check", "--core", "--card"], &["check", "--json"], &["parse", "--ast"]] {
            let (code, _, err) = wye(&[args, &[file.as_str()]].concat());
            let want = if name == "gap" && args[0] == "parse" { 0 } else { want };
            assert_eq!(code, want, "{name} {args:?}: {err}");
        }
    }
}

/// Windows 上存 UTF-8 常带一个看不见的文件头。它不是程序的一部分；出现在别处照旧报错。
#[test]
fn a_byte_order_mark_at_the_start_of_a_file_is_not_part_of_the_program() {
    let text = std::fs::read_to_string(root().join("examples/01_file_exists.wye")).unwrap();
    let with_mark = scratch("bom.wye", format!("\u{feff}{text}").as_bytes());
    let (code, out, err) = wye(&["check", &with_mark]);
    assert_eq!(code, 0, "{out}{err}");
    let in_the_middle = scratch("bom-inside.wye", text.replacen("check ", "check \u{feff}", 1).as_bytes());
    let (code, _, err) = wye(&["check", &in_the_middle]);
    assert_eq!(code, 1, "{err}");
    // 报错的行列不因为去掉了文件头而错位：错的那个词前面有多少个字符，列号就是多少加一。
    let (before, wrong) = ("check t() -> Finding { ", "Finding::pas()");
    let broken = scratch("bom-broken.wye", format!("\u{feff}{before}{wrong} }}").as_bytes());
    let (code, _, err) = wye(&["check", &broken]);
    assert!(code == 1 && err.contains(&format!(":1:{}\n", before.chars().count() + 1)), "{err}");
}

/// 打包：四层都过、几丁也放行，才写文件。
#[test]
fn build_writes_a_package_only_when_everything_passes() {
    let out_file = scratch("built.wyep", b"");
    std::fs::remove_file(&out_file).unwrap();
    let (code, out, err) = wye(&["build", "crates/wye-perms/tests/bad/undeclared_read.wye", "-o", &out_file]);
    assert!(code == 1 && out.is_empty() && err.starts_with("错误："), "{out}{err}");
    assert!(!Path::new(&out_file).exists());
    let (code, _, err) = wye(&["build", "crates/wye-perms/tests/policy/proc_environ.wye", "--policy", "examples/sample.policy", "-o", &out_file]);
    assert!(code == 1 && !Path::new(&out_file).exists(), "{err}");

    let (code, out, err) = wye(&["build", "examples/07_ssh_password_login.wye", "--policy", "examples/sample.policy", "-o", &out_file]);
    assert_eq!(code, 0, "{out}{err}");
    let package = std::fs::read(&out_file).unwrap();
    assert_eq!(chitin::admit(&package).unwrap().steps(), 5_615_718);
    // 同一个程序打出来的包，每次都一样。
    let again = scratch("built-again.wyep", b"");
    assert_eq!(wye(&["build", "examples/07_ssh_password_login.wye", "-o", &again]).0, 0);
    assert_eq!(std::fs::read(&again).unwrap(), package);
    // 带函数的程序打出来是版本 1 的包（开头四个字节后面那一个），几丁照样核对。
    assert_eq!(package[..5], *b"WYE\0\0");
    let (code, out, err) = wye(&["build", "examples/14_tmp_mount_options.wye", "--policy", "examples/sample.policy", "-o", &out_file]);
    assert_eq!(code, 0, "{out}{err}");
    let package = std::fs::read(&out_file).unwrap();
    assert_eq!(package[..5], *b"WYE\0\x01");
    let admitted = chitin::admit(&package).unwrap();
    assert_eq!((admitted.steps(), admitted.program().funcs.len()), (6_690_890, 3));
    // 带着理由的程序打出来是版本 3 的包；理由在包里，几丁照着它核对，算出来的是同一个数。
    let (code, out, err) = wye(&["build", "examples/16_local_port_range.wye", "--policy", "examples/sample.policy", "-o", &out_file]);
    assert_eq!(code, 0, "{out}{err}");
    let package = std::fs::read(&out_file).unwrap();
    assert_eq!(package[..5], *b"WYE\0\x03");
    let admitted = chitin::admit(&package).unwrap();
    assert_eq!((admitted.steps(), admitted.program().proofs.len()), (2_792_670, 1));
    let (code, out, _) = wye(&["check", "--json", "examples/16_local_port_range.wye"]);
    assert!(code == 0 && out.contains("\"worst\":{\"steps\":2792670,\"bytes\":65536},\"proofs\":1,"), "{out}");
    let (_, out, _) = wye(&["check", "--json", "examples/15_password_warn_age.wye"]);
    assert!(!out.contains("proofs"), "{out}");
    // 循环里改着的数靠不变式才说得清的程序打出来是版本 7 的包：不变式的表排在理由后面，几丁一条一条核对。
    let (code, out, err) = wye(&["build", "examples/19_root_login_written_twice.wye", "--policy", "examples/sample.policy", "-o", &out_file]);
    assert_eq!(code, 0, "{out}{err}");
    let package = std::fs::read(&out_file).unwrap();
    assert_eq!(package[..5], *b"WYE\0\x07");
    let admitted = chitin::admit(&package).unwrap();
    assert_eq!((admitted.steps(), admitted.program().proofs.len(), admitted.program().invariants.len()), (2_644_127, 3, 1));
    let (code, out, _) = wye(&["check", "--json", "examples/19_root_login_written_twice.wye"]);
    assert!(code == 0 && out.contains("\"worst\":{\"steps\":2644127,\"bytes\":73728},\"proofs\":3,\"invariants\":1,"), "{out}");
    let (_, out, _) = wye(&["check", "--json", "examples/16_local_port_range.wye"]);
    assert!(!out.contains("invariants"), "{out}");
    // 按字节看文字的程序打出来是版本 9 的包：版本号后面多一个字节，一位一种特性（这里只有“按字节看文字”那一位）。
    let (code, out, err) = wye(&["build", "examples/20_odd_account_names.wye", "--policy", "examples/sample.policy", "-o", &out_file]);
    assert_eq!(code, 0, "{out}{err}");
    let package = std::fs::read(&out_file).unwrap();
    assert_eq!(package[..6], *b"WYE\0\x09\x02");
    let admitted = chitin::admit(&package).unwrap();
    assert_eq!((admitted.steps(), admitted.program().proofs.len(), admitted.program().invariants.len()), (682_075, 1, 0));
    let (code, out, _) = wye(&["check", "--json", "examples/20_odd_account_names.wye"]);
    assert!(code == 0 && out.contains("\"worst\":{\"steps\":682075,\"bytes\":73728},\"proofs\":1,") && !out.contains("invariants"), "{out}");
    // 自己定义了类型的也是版本 9：特性位里是“自己定义的类型”那一位。类型表跟在特性位后面，里面没有名字。
    let (code, out, err) = wye(&["build", "examples/21_privileged_group_members.wye", "--policy", "examples/sample.policy", "-o", &out_file]);
    assert_eq!(code, 0, "{out}{err}");
    let package = std::fs::read(&out_file).unwrap();
    assert_eq!(package[..6], *b"WYE\0\x09\x04");
    for word in ["Group", "Line", "Entry", "Broken", "gid", "rest"] {
        assert!(!package.windows(word.len()).any(|w| w == word.as_bytes()), "包里有 {word}");
    }
    let admitted = chitin::admit(&package).unwrap();
    assert_eq!((admitted.steps(), admitted.program().types.len(), admitted.program().proofs.len()), (7_418_049, 2, 0));
    let (code, out, _) = wye(&["check", "--json", "examples/21_privileged_group_members.wye"]);
    assert!(code == 0 && out.contains("\"worst\":{\"steps\":7418049,\"bytes\":65536}") && !out.contains("proofs"), "{out}");
    for args in [&["build"][..], &["build", "examples/07_ssh_password_login.wye"], &["build", "-o", &out_file]] {
        assert_eq!(wye(args).0, 2, "{args:?}");
    }
}

#[test]
fn a_probe_becomes_rust_and_never_a_package() {
    let source = "examples/probes/auth_line.wye";
    let (code, out, err) = wye(&["check", "--card", source]);
    assert_eq!((code, err.as_str()), (0, ""));
    assert!(out.contains("probe auth_line　探针，输入最长 4 KB，给出 Option<Result<(Str, Str, Str), Str>>；什么都不碰；最坏 116,446 步（预算 120,000）"), "{out}");
    assert!(out.contains("什么都不碰：不看文件、端口、进程") && !out.contains("检查 auth_line"), "{out}");
    let (_, out, _) = wye(&["check", "--json", source]);
    assert!(out.contains("\"ok\":true,\"probe\":\"auth_line\""), "{out}");

    let made = scratch("made.rs", b"");
    std::fs::remove_file(&made).unwrap();
    // 打不成程序包，什么都不写。
    let (code, _, err) = wye(&["build", source, "-o", &made]);
    assert!(code == 1 && err.contains("打不成程序包") && !Path::new(&made).exists(), "{err}");
    // 检查写不成 Rust；没过检查的也不行。
    for (file, says) in [("examples/07_ssh_password_login.wye", "不是探针"), ("crates/wye-perms/tests/bad/probe_reads_undeclared.wye", "探针里不能调用")] {
        let (code, _, err) = wye(&["rust", file, "-o", &made]);
        assert!(code == 1 && err.contains(says) && !Path::new(&made).exists(), "{err}");
    }
    let (code, out, err) = wye(&["rust", source, "-o", &made]);
    assert_eq!((code, err.as_str()), (0, ""), "{out}");
    let code = std::fs::read_to_string(&made).unwrap();
    // 注释里只有文件名，没有路径：在哪台机器上生成都一样。
    assert!(code.contains("/// 来自 auth_line.wye。最坏 116446 步") && code.contains("pub fn auth_line<'a>("));
    // 探针自己定义的函数跟着写出来，不公开；探针里调用了它两次。
    let (code, out, err) = wye(&["rust", "examples/probes/fstab_line.wye", "-o", &made]);
    assert_eq!((code, err.as_str()), (0, ""), "{out}");
    let code = std::fs::read_to_string(&made).unwrap();
    assert!(code.contains("pub fn fstab_line<'a>(") && code.contains("\nfn fstab_line__field<'a>(") && code.matches("fstab_line__field(").count() == 2, "{code}");
    for args in [&["rust"][..], &["rust", source], &["rust", "-o", &made], &["rust", source, "--fast", "-o", &made]] {
        assert_eq!(wye(args).0, 2, "{args:?}");
    }
}

/// 探针直接写成机器码（`wye native`）：一种是给链接器的文件，一种是自己就能跑的 Linux 程序。
/// 机器码对不对不在这里看（`wye-native` 的测试真的执行它），这里看的是命令行。
#[test]
fn a_probe_becomes_machine_code_without_going_through_rust() {
    let made = scratch("made.o", b"");
    std::fs::remove_file(&made).unwrap();
    // 检查、修复、没过检查的：都不出，什么都不写。
    for (file, says) in [
        ("examples/07_ssh_password_login.wye", "是一项检查，不是探针"),
        ("examples/fixes/crontab_world_writable.wye", "是一项修复，不是探针"),
        ("crates/wye-perms/tests/bad/probe_reads_undeclared.wye", "探针里不能调用"),
    ] {
        let (code, _, err) = wye(&["native", file, "-o", &made]);
        assert!(code == 1 && err.contains(says) && !Path::new(&made).exists(), "{err}");
    }
    let (passwd, fstab) = ("examples/probes/passwd_line.wye", "examples/probes/fstab_line.wye");
    let (code, out, err) = wye(&["native", passwd, fstab, "-o", &made, "--layout"]);
    assert_eq!((code, err.as_str()), (0, ""), "{out}");
    let lines: Vec<&str> = out.lines().collect();
    assert!(lines[0].starts_with("生成  ") && lines[0].contains("made.o（给链接器的文件，x86-64，") && lines[0].ends_with(" 字节；直接出的机器码，没有经过 Rust）"), "{out}");
    assert_eq!(lines[1], "  probe passwd_line　探针，输入最长 4 KB，给出 Option<(Str, Int, Str)>；什么都不碰；最坏 238 步（预算 240）；不读文件，数组 224 字节（预算 224 字节）；一定终止");
    assert!(lines[2].starts_with("    函数 wye_passwd_line：机器码 ") && lines[2].ends_with(" 字节，结果占 6 个字"), "{out}");
    assert_eq!(
        lines[3..9],
        [
            "      第 0 个字：结果有没有（0 是 None，1 是 Some）",
            "      第 1 个字：结果里面的值的第 0 个成员的地址",
            "      第 2 个字：结果里面的值的第 0 个成员的字节数",
            "      第 3 个字：结果里面的值的第 1 个成员（整数）",
            "      第 4 个字：结果里面的值的第 2 个成员的地址",
            "      第 5 个字：结果里面的值的第 2 个成员的字节数",
        ]
    );
    assert!(lines[9].starts_with("  probe fstab_line　") && lines[10].starts_with("    函数 wye_fstab_line：机器码 ") && lines.len() == 16, "{out}");
    // 出来的是 Linux 认的文件：64 位、低位在前；第 16 个字节是种类，1 是给链接器的。两个函数的名字都在里面。
    let file = std::fs::read(&made).unwrap();
    let holds = |name: &[u8]| file.windows(name.len()).any(|w| w == name);
    assert!(file.starts_with(b"\x7fELF\x02\x01\x01") && file[16..20] == [1, 0, 62, 0] && holds(b"\0wye_passwd_line\0wye_fstab_line\0"), "{:?}", &file[..20]);
    // 没有用公理的：文件里没有“要别人填的地方”那张表。
    assert!(!holds(b".rela") && !out.contains("要外面给的函数"), "{out}");
    // 用了公理的探针：多印一段“要外面给的函数”，怎么摆也印出来；文件里有它的名字和那张表。出不了自己能跑的程序。
    let allow = "examples/probes/allow_line.wye";
    let (code, out, err) = wye(&["native", allow, "-o", &made, "--layout"]);
    assert_eq!((code, err.as_str()), (0, ""), "{out}");
    assert!(
        out.ends_with(
            "    要外面给的函数 wye_axiom_host_bits(args, out)：给它 2 个字，它交 1 个字；它用的栈不算在上面\n      args 指着的：\n        第 0 个字：第 0 个参数的地址\n        第 1 个字：第 0 个参数的字节数\n      out 指着的：\n        第 0 个字：结果（整数）\n"
        ),
        "{out}"
    );
    let file = std::fs::read(&made).unwrap();
    let holds = |name: &[u8]| file.windows(name.len()).any(|w| w == name);
    assert!(holds(b"\0wye_allow_line\0wye_axiom_host_bits\0") && holds(b"\0.rela.text\0"));
    std::fs::remove_file(&made).unwrap();
    let (code, _, err) = wye(&["native", allow, "--exe", "-o", &made]);
    assert!(code == 1 && err.contains("用了公理 `host_bits`") && err.contains("不带 --exe") && !Path::new(&made).exists(), "{err}");
    // 不加 --layout 就不印怎么摆。
    let (code, out, _) = wye(&["native", passwd, "-o", &made]);
    assert!(code == 0 && out.lines().count() == 3 && !out.contains("第 0 个字"), "{out}");
    // 自己就能跑的程序：种类是 2。一次只放一个探针。
    let (code, out, err) = wye(&["native", passwd, "--exe", "-o", &made]);
    assert_eq!((code, err.as_str()), (0, ""), "{out}");
    assert!(out.contains("made.o（Linux 程序，x86-64，") && out.contains("\n    入口：机器码 "), "{out}");
    let file = std::fs::read(&made).unwrap();
    assert!(file.starts_with(b"\x7fELF\x02\x01\x01") && file[16..20] == [2, 0, 62, 0] && file.len() < 8192, "{}", file.len());
    // 一段文字进、一个字节的缓冲区出的探针：出来的程序从标准输入读、往标准输出写。
    let (code, out, err) = wye(&["native", "examples/probes/tokens.wye", "--exe", "-o", &made]);
    assert_eq!((code, err.as_str()), (0, ""), "{out}");
    assert!(out.ends_with("    从标准输入读，把写进 out 的字节写到标准输出；给出 Err 的时候什么也不写，以 3 结束\n"), "{out}");
    std::fs::remove_file(&made).unwrap();
    let ints = scratch("ints.wye", b"probe ints(p: Str max 9, out: &mut [Int; max 3]) -> Int budget steps 100, bytes 1K total { if p.is_empty() { out.push(1); } out.len() }");
    // 往外写的探针别的样子：文字还是从命令行拿，结果后面接着印出缓冲区里写了什么。
    let (code, out, err) = wye(&["native", &ints, "--exe", "-o", &made]);
    assert_eq!((code, err.as_str()), (0, ""), "{out}");
    assert!(out.ends_with("    结果后面接着印出写进 out 的东西
") && !out.contains("标准输入") && !out.contains("自己带着一块栈"), "{out}");
    std::fs::remove_file(&made).unwrap();
    std::fs::remove_file(&ints).unwrap();
    // 要的栈比系统给的那一块的一半还多的：程序自己带着一块，命令行说出来。
    let wide = scratch("wide.wye", b"probe wide(p: Str max 9) -> Int budget steps 100, bytes 8M total { let mut xs: [Int; max 1M] = []; if p.is_empty() { xs.push(1); } xs.len() }");
    let (code, out, err) = wye(&["native", &wide, "--exe", "-o", &made]);
    assert_eq!((code, err.as_str()), (0, ""), "{out}");
    assert!(out.ends_with("    要的栈比系统给的那一块的一半还多：程序自己带着一块栈，一进来就换过去
"), "{out}");
    assert!(std::fs::read(&made).unwrap().len() < 8192);
    std::fs::remove_file(&made).unwrap();
    std::fs::remove_file(&wide).unwrap();
    for args in [&["native"][..], &["native", passwd], &["native", "-o", &made], &["native", passwd, "--fast", "-o", &made], &["native", passwd, fstab, "--exe", "-o", &made]] {
        assert_eq!(wye(args).0, 2, "{args:?}");
    }
}

/// 可信基清单（`wye trust`）：核对过的、信着的、没有人保证的，一样一样列出来。公理在卡片上和清单里都印着。
#[test]
fn the_trusted_base_of_a_program_is_listed() {
    let source = "examples/probes/allow_line.wye";
    let axiom = "host_bits(net: Str max 4K) -> Int，保证 result >= -1 && result <= 128，每次调用记 200 步";
    let (code, out, err) = wye(&["check", "--card", source]);
    assert_eq!((code, err.as_str()), (0, ""), "{out}");
    assert!(out.contains("probe allow_line　探针，输入最长 4 KB，给出 Option<Int>；自己什么都不碰，信着 1 条公理（host_bits）；最坏 574 步（预算 600）；不读文件；一定终止（公理照写的数记）"), "{out}");
    assert!(out.contains(&format!("  信着的东西（没有核对：这几个函数是程序外面的代码；它们保证什么、一次花多少步，是程序里写的，没有谁查过）\n    {axiom}\n")), "{out}");

    let (code, out, err) = wye(&["trust", source]);
    assert_eq!((code, err.as_str()), (0, ""), "{out}");
    for line in [
        "  可信基清单：探针 allow_line",
        "  核对过的（写程序的一侧查一遍；几丁照自己的那份规则从头再查一遍，两边都过了才算）",
        "  信着的：检查器和执行的一方",
        "  信着的：这个程序自己带来的",
        "    公理 1 条：程序外面的代码，函数体不在这里，没有谁核对过。下面每一行都是程序里写的，照着信的：",
        &format!("      {axiom}"),
        "  信着的：别人的",
        "  没有人保证的",
    ] {
        assert!(out.lines().any(|l| l == line), "少了一行「{line}」：\n{out}");
    }
    let (_, out, _) = wye(&["trust", "--json", source]);
    assert!(out.contains("\"ok\":true,\"probe\":\"allow_line\"") && out.contains("\"trust\":\"可信基清单：探针 allow_line\\n") && out.contains(&format!("\\n    {axiom}\\n")), "{out}");
    // 没有用公理的也有这一段，写明没有。给目录就是里面每个程序一份。
    let (code, out, err) = wye(&["trust", "examples"]);
    assert_eq!((code, err.as_str()), (0, ""), "{out}");
    assert_eq!(out.matches("  可信基清单：检查 ").count(), 21, "{out}");
    assert_eq!(out.matches("    没有。它没有用公理：除了标准库，不调用程序外面的任何代码").count(), 21, "{out}");
    assert_eq!(out.matches("    带着 1 条循环不变式：循环里改着的数之间一直成立的关系。也是写程序的一侧找的，不用信——几丁核对它进循环的时候成立、转一圈以后还成立，核对不了就拒").count(), 1, "{out}");
    assert!(out.contains("    替程序碰系统的那一层（这个程序用到 fs::read）"), "{out}");
    // 模块没有清单；没过检查的也没有。
    let (code, out, _) = wye(&["trust", "examples/modules/text.wye"]);
    assert!(code == 0 && out.contains("模块没有自己的可信基清单") && !out.contains("  可信基清单："), "{out}");
    let (code, out, err) = wye(&["trust", "crates/wye-bounds/tests/bad/axiom_result_unbounded.wye"]);
    assert!(code == 1 && !out.contains("可信基清单") && !err.contains("可信基清单"), "{out}{err}");
    assert_eq!(wye(&["trust"]).0, 2);

    // 写成 Rust：公理不在生成的文件里，只有对它的调用；去哪里找它可以改。打不成程序包。
    let made = scratch("trusting.rs", b"");
    let (code, out, err) = wye(&["rust", source, "-o", &made]);
    assert_eq!((code, err.as_str()), (0, ""), "{out}");
    let text = std::fs::read_to_string(&made).unwrap();
    assert!(text.contains("//! 这个文件里的探针用了公理：程序外面的代码，没有核对过。下面这几个函数要放在 `super::axioms` 里：\n//!\n//!     pub fn host_bits(net: &str) -> i64\n"), "{text}");
    assert!(text.contains("let r = super::axioms::host_bits(a0_0); if !(r >= -1i64 && r <= 128i64) { return Err(Refused::Broken); } r") && !text.contains("fn allow_line__host_bits"), "{text}");
    assert!(text.contains(&format!("/// 信着的、没有核对的外面的代码（在 `super::axioms` 里）：{axiom}\n")), "{text}");
    let (code, _, err) = wye(&["rust", source, "--axioms", "crate::outside", "-o", &made]);
    assert_eq!((code, err.as_str()), (0, ""));
    let text = std::fs::read_to_string(&made).unwrap();
    assert!(text.contains("要放在 `crate::outside` 里") && text.contains("crate::outside::host_bits(a0_0)") && !text.contains("super::axioms"), "{text}");
    std::fs::remove_file(&made).unwrap();
    // 交出文字的公理（S17）：要给出的函数，交出来的文字和收到的是同一个生命期；调用后面紧跟着量长度。
    let (code, out, err) = wye(&["rust", "examples/probes/proxy_pass_line.wye", "-o", &made]);
    assert_eq!((code, err.as_str()), (0, ""), "{out}");
    let text = std::fs::read_to_string(&made).unwrap();
    assert!(text.contains("//!     pub fn url_host<'a>(url: &'a str) -> Option<&'a str>\n"), "{text}");
    assert!(text.contains("let r = super::axioms::url_host(a0_0); if !((match &r { Some(t0) => t0.len() <= 255usize, None => true })) { return Err(Refused::Broken); } r"), "{text}");
    std::fs::remove_file(&made).unwrap();
    let (code, out, err) = wye(&["check", "--card", "examples/probes/proxy_pass_line.wye"]);
    assert_eq!((code, err.as_str()), (0, ""), "{out}");
    assert!(out.contains("    Option<Str>（里面的文字是从给它的文字里切出来的、写在程序里的，或者下面那几个外面的函数交出来的）\n") && out.contains("    url_host(url: Str max 4K) -> Option<Str> max 255，每次调用记 300 步\n"), "{out}");
    let (code, _, err) = wye(&["rust", source, "--axioms", "crate::outside; fn evil()", "-o", &made]);
    assert!(code == 1 && err.contains("不是一个模块的路径") && !Path::new(&made).exists(), "{err}");
    let (code, _, err) = wye(&["build", source, "-o", &made]);
    assert!(code == 1 && err.contains("打不成程序包") && !Path::new(&made).exists(), "{err}");
}

/// 修复：检查、卡片、打包都认得它；打出来是版本 5 的包，写不成 Rust。
#[test]
fn a_fix_is_checked_and_packed_but_says_it_changes_things() {
    let source = "examples/fixes/crontab_world_writable.wye";
    let (code, out, err) = wye(&["check", "--policy", "examples/sample.policy", "examples/fixes"]);
    assert_eq!((code, err.as_str()), (0, ""), "{out}");
    assert_eq!(out.matches("通过（语法、类型、权限、预算、示例的政策）").count(), 3, "{out}");
    assert!(out.contains("fix crontab_world_writable　修复；会去掉 /etc/crontab 的“其他用户可写”；看属性 /etc/crontab；5 种结论；最坏 166 步（预算 200）；不读文件；一定终止"), "{out}");
    assert!(out.contains("fix pkexec_setuid　修复；会去掉 /usr/bin/pkexec 的 SUID、SGID 位；看属性 /usr/bin/pkexec；5 种结论；最坏 166 步（预算 200）；不读文件；一定终止"), "{out}");
    let (code, out, _) = wye(&["check", "--card", source]);
    assert_eq!(code, 0);
    for line in ["  修复 crontab_world_writable", "  会改的东西（已核对：程序能做的动作就是这些，每一样最多做一次）", "    去掉“其他用户可写”：/etc/crontab", "    改了：/etc/crontab 不再让其他用户写", "  改动怎么交代（已核对：动作交出的每份回执，在每条路上恰好交代一次）", "  怎么撤回（执行它的程序守的规矩，不是这里核对的）"] {
        assert!(out.lines().any(|l| l == line), "少了一行「{line}」：\n{out}");
    }
    assert!(!out.contains("检查 crontab_world_writable"), "{out}");
    let (_, out, _) = wye(&["check", "--json", source]);
    assert!(out.contains("\"ok\":true,\"fix\":\"crontab_world_writable\"") && out.contains("\"worst\":{\"steps\":166,\"bytes\":0}"), "{out}");
    let (code, out, _) = wye(&["parse", "--ast", source]);
    assert!(code == 0 && out.contains("\n(fix\n  crontab_world_writable\n") && out.contains("(tightens \"/etc/crontab\")"), "{out}");
    let (code, out, _) = wye(&["check", "--core", source]);
    assert!(code == 0 && out.contains("(fix crontab_world_writable)") && out.contains("(tightens \"/etc/crontab\")"), "{out}");
    assert!(out.contains("(call Outcome::done $") && out.contains("Change"), "{out}");
    let (code, out, _) = wye(&["check", "--core", "examples/fixes/pkexec_setuid.wye"]);
    assert!(code == 0 && out.contains("(demotes \"/usr/bin/pkexec\")") && out.contains("(call fs::demote \"/usr/bin/pkexec\")"), "{out}");
    // 可信基清单上写着回执是核对过的、撤回是信着的。
    let (code, out, _) = wye(&["trust", source]);
    assert!(code == 0 && out.contains("动作交出的每份回执，在每条路上恰好交代一次") && out.contains("这是解释器守的规矩，不是核对出来的"), "{out}");

    let out_file = scratch("fix.wyep", b"");
    let (code, out, err) = wye(&["build", source, "--policy", "examples/sample.policy", "-o", &out_file]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(out.contains("\n  fix crontab_world_writable　修复；会去掉 /etc/crontab"), "{out}");
    let package = std::fs::read(&out_file).unwrap();
    assert_eq!(package[..5], *b"WYE\0\x06");
    let admitted = chitin::admit(&package).unwrap();
    assert!(admitted.program().is_fix());
    assert_eq!((admitted.steps(), admitted.program().contract.tightens.len(), admitted.program().contract.demotes.len()), (166, 1, 0));
    // 政策不让改的打不成包；写不成 Rust。
    let elsewhere = scratch("fix-elsewhere.wye", std::fs::read_to_string(root().join(source)).unwrap().replace("/etc/crontab", "/boot/crontab").as_bytes());
    std::fs::remove_file(&out_file).unwrap();
    let (code, _, err) = wye(&["build", &elsewhere, "--policy", "examples/sample.policy", "-o", &out_file]);
    assert!(code == 1 && err.contains("不允许改 \"/boot/crontab\"") && !Path::new(&out_file).exists(), "{err}");
    let elsewhere = scratch("fix-su-elsewhere.wye", std::fs::read_to_string(root().join("examples/fixes/pkexec_setuid.wye")).unwrap().replace("/usr/bin/pkexec", "/etc/pkexec").as_bytes());
    let (code, _, err) = wye(&["build", &elsewhere, "--policy", "examples/sample.policy", "-o", &out_file]);
    assert!(code == 1 && err.contains("不允许去掉 \"/etc/pkexec\" 的 SUID、SGID 位") && !Path::new(&out_file).exists(), "{err}");
    let (code, _, err) = wye(&["rust", source, "-o", &out_file]);
    assert!(code == 1 && err.contains("是一项修复，不是探针") && !Path::new(&out_file).exists(), "{err}");
    // 检查里写了动作：说得出是哪一层、为什么。
    let (code, out, _) = wye(&["check", "--json", "crates/wye-types/tests/bad/tighten_in_check.wye"]);
    assert!(code == 1 && out.contains("\"ok\":false,\"layer\":\"types\"") && out.contains("只有修复里能用"), "{out}");
    let (code, out, _) = wye(&["check", "--json", "crates/wye-perms/tests/bad/tighten_in_loop.wye"]);
    assert!(code == 1 && out.contains("\"ok\":false,\"layer\":\"perms\"") && out.contains("动作不能写在循环里"), "{out}");
    // 回执没有交代：类型那一层拒。
    let (code, out, _) = wye(&["check", "--json", "crates/wye-types/tests/bad/receipt_not_accounted.wye"]);
    assert!(code == 1 && out.contains("\"ok\":false,\"layer\":\"types\"") && out.contains("还没有交代"), "{out}");
}

/// 程序用别的文件里的函数：模块是同一个目录下的 `名字.wye`。
#[test]
fn a_program_can_use_functions_from_another_file() {
    // 目录里四个模块、四项检查。模块没有程序体，查到权限为止；检查四层都查，引入的函数算在它的账上。
    let (code, out, err) = wye(&["check", "examples/modules"]);
    assert_eq!((code, err.as_str()), (0, ""), "{out}");
    assert_eq!((out.matches("通过（语法、类型、权限、预算）  ").count(), out.matches("通过（语法、类型、权限）  ").count()), (4, 4), "{out}");
    // 带契约的函数在模块里就单独核对了预算。
    assert!(out.contains("  module login_defs　2 个函数：field、days（都带契约，已单独核对：field 调用一次最多 1,606,693 步，days 调用一次最多 1,607,243 步）"), "{out}");
    assert!(out.contains("  module text　3 个函数：field、key_value、has_option（花多少步，在用到它们的程序里算）"), "{out}");
    // 模块里除了函数还可以放类型。
    assert!(out.contains("  module group　2 个类型：Group、Line；1 个函数：parse（花多少步，在用到它们的程序里算）"), "{out}");
    assert!(out.contains("  check tmp_mount_options　读 /etc/fstab；4 种结论；最坏 6,690,890 步（预算 7,000,000）；读进 16 KB（预算 16 KB）；一定终止"), "{out}");
    // 政策只管有契约的。
    let (code, out, _) = wye(&["check", "--policy", "examples/sample.policy", "examples/modules"]);
    assert_eq!((code, out.matches("通过（语法、类型、权限、预算、示例的政策）  ").count(), out.matches("通过（语法、类型、权限）  ").count()), (0, 4, 4), "{out}");

    let (code, out, _) = wye(&["check", "--json", "examples/modules/text.wye", "examples/modules/weak_password_hash.wye"]);
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(code, 0);
    assert!(lines[0].ends_with("\"ok\":true,\"module\":\"text\",\"passed\":[\"syntax\",\"types\",\"perms\"]}"), "{out}");
    assert!(lines[1].contains("\"ok\":true,\"check\":\"weak_password_hash\",\"passed\":[\"syntax\",\"types\",\"perms\",\"bounds\"],\"worst\":{\"steps\":7747291,\"bytes\":32768}"), "{out}");

    let (code, out, _) = wye(&["parse", "--ast", "examples/modules/mount.wye"]);
    assert!(code == 0 && out.contains("module mount　1 个函数：hardened") && out.contains("(module") && out.contains("(use text has_option)"), "{out}");

    // 打出来的包里没有模块：和函数写在自己文件里的那一份一字不差。
    let (apart, together) = (scratch("modules_apart.pkg", b""), scratch("modules_together.pkg", b""));
    let (code, out, err) = wye(&["build", "examples/modules/tmp_mount_options.wye", "-o", &apart]);
    assert_eq!((code, err.as_str()), (0, ""), "{out}");
    assert_eq!(wye(&["build", "examples/14_tmp_mount_options.wye", "-o", &together]).0, 0);
    let bytes = std::fs::read(&apart).unwrap();
    assert!(!bytes.is_empty() && bytes == std::fs::read(&together).unwrap());
    // 带契约的函数也一样：契约跟着函数进包（版本 2）。
    assert_eq!(wye(&["build", "examples/modules/password_warn_age.wye", "-o", &apart]).0, 0);
    assert_eq!(wye(&["build", "examples/15_password_warn_age.wye", "-o", &together]).0, 0);
    let bytes = std::fs::read(&apart).unwrap();
    assert!(bytes.starts_with(b"WYE\0\x02") && bytes == std::fs::read(&together).unwrap());
    // 类型也一样：从模块里引入的，和写在自己文件里的，打出来一个字节不差。
    assert_eq!(wye(&["build", "examples/modules/privileged_group_members.wye", "-o", &apart]).0, 0);
    assert_eq!(wye(&["build", "examples/21_privileged_group_members.wye", "-o", &together]).0, 0);
    let bytes = std::fs::read(&apart).unwrap();
    assert!(bytes.starts_with(b"WYE\0\x09\x04") && bytes == std::fs::read(&together).unwrap());
    // 只有类型的文件也是模块。
    let kinds = scratch("kinds.wye", "enum Kind { Nil, Num(Int) }\nstruct Pair { kind: Kind, at: Int }\n".as_bytes());
    let (code, out, err) = wye(&["check", &kinds]);
    assert_eq!((code, err.as_str()), (0, ""), "{out}");
    assert!(out.contains("  module kinds　2 个类型：Kind、Pair\n"), "{out}");
    // 名字当不了模块名的，指着文件里最前面的那一样说。
    let named = scratch("Kinds.wye", "enum Kind { Nil, Num(Int) }\n".as_bytes());
    let (code, out, _) = wye(&["check", "--json", &named]);
    assert!(code == 1 && out.contains("\"layer\":\"syntax\"") && out.contains("\"line\":1,\"col\":1,") && out.contains("这个文件只有类型，是一个模块；可是 `Kinds` 不能当模块的名字"), "{out}");
    // 模块里带契约的函数单独核对过不了：错报在预算这一层。
    let lib = scratch("contract_lib.wye", "fn count(n: Int) -> Int ensures result >= 0 {\n    let mut s = 0;\n    for _ in 0..n { s += 1; }\n    s\n}\n".as_bytes());
    let (code, out, _) = wye(&["check", "--json", &lib]);
    assert!(code == 1 && out.contains("\"ok\":false,\"layer\":\"bounds\"") && out.contains("\"line\":3,\"col\":17,") && !out.contains("\"via\""), "{out}");
    // 模块自己打不成包。
    let (code, _, err) = wye(&["build", "examples/modules/text.wye", "-o", &apart]);
    assert!(code == 1 && err.contains("文件里只有函数，没有 check"), "{err}");
}

/// 错在引入的模块里：说的是模块那个文件的哪一行；给程序读的结果里多一项 `file`。
#[test]
fn an_error_in_a_module_names_the_module_file() {
    let lib = scratch("cli_lib.wye", "fn twice(n: Int) -> Int {\n    n.trim()\n}\n".as_bytes());
    let main = scratch("cli_main.wye", "use cli_lib::{twice};\ncheck t() -> Finding budget steps 100 total {\n    if twice(1) > 0 { }\n    Finding::pass()\n}\n".as_bytes());
    let (code, out, err) = wye(&["check", &main]);
    assert_eq!((code, out.as_str()), (1, ""));
    assert!(err.contains(&format!("--> {lib}:2:")) && err.contains(" 2 |     n.trim()"), "{err}");
    let (code, out, _) = wye(&["check", "--json", &main]);
    assert_eq!(code, 1);
    assert!(out.contains("\"ok\":false,\"layer\":\"types\",\"error\":{\"file\":") && out.contains("cli_lib.wye\",\"line\":2,"), "{out}");
    // 单独查这个模块，是同一个错，在它自己的文件里：没有 `file` 这一项。
    let (code, out, _) = wye(&["check", "--json", &lib]);
    assert!(code == 1 && out.contains("\"layer\":\"types\",\"error\":{\"line\":2,"), "{out}");
    // 打包也一样拦得住，报的也是模块的文件。
    let (code, _, err) = wye(&["build", &main, "-o", &scratch("cli_main.pkg", b"")]);
    assert!(code == 1 && err.contains(&format!("--> {lib}:2:")), "{err}");

    // 错在函数里、是照着某一次调用算出来的：模块的文件和行列，加上程序里的那一次调用。
    let share = scratch("cli_share.wye", "fn share(total: Int, parts: Int) -> Int {\n    total / parts\n}\n".as_bytes());
    let text = "use cli_share::{share};\ncheck t() -> Finding reads \"/etc/x\" budget steps 100_000, bytes 1K total {\n    let Ok(text) = fs::read(\"/etc/x\", max: 1K) else { return Finding::skipped(\"读不了\"); };\n    let Some(n) = text.trim().parse_int() else { return Finding::skipped(\"不是数字\"); };\n    if share(100, n) > 0 { }\n    Finding::pass()\n}\n";
    let main = scratch("cli_divides.wye", text.as_bytes());
    let (code, _, err) = wye(&["check", &main]);
    assert!(code == 1 && err.contains(&format!("--> {share}:2:13")) && err.contains(&format!("这一次是 {main}:5:8 的调用")), "{err}");
    let (_, out, _) = wye(&["check", "--json", &main]);
    assert!(out.contains("\"layer\":\"bounds\"") && out.contains("cli_share.wye\",\"line\":2,\"col\":13,") && out.contains("\"via\":{\"line\":5,\"col\":8}"), "{out}");

    // 找不到模块：说文件该放在哪。
    let main = scratch("cli_lost.wye", "use cli_nowhere::{f};\ncheck t() -> Finding budget steps 100 total {\n    if f() > 0 { }\n    Finding::pass()\n}\n".as_bytes());
    let (code, _, err) = wye(&["check", &main]);
    assert!(code == 1 && err.contains("找不到模块 `cli_nowhere`") && err.contains("cli_nowhere.wye") && err.contains(&format!("--> {main}:1:5")), "{err}");

    // 只有函数的文件是模块，文件名就是它的名字：起了一个写不进 use 的名字，要说出来。
    let odd = scratch("07-cli.wye", b"fn one() -> Int { 1 }\n");
    let (code, out, _) = wye(&["check", "--json", &odd]);
    assert!(code == 1 && out.contains("\"layer\":\"syntax\"") && out.contains("不能当模块的名字"), "{out}");
}
