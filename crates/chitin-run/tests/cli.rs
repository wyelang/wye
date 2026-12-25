//! 命令行 `chitin`：退出码、JSON，坏的程序包。

use std::path::Path;
use std::process::Command;

fn chitin(args: &[&str]) -> (i32, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_chitin")).args(args).output().unwrap();
    let code = out.status.code().filter(|c| (0..=5).contains(c)).unwrap_or(-1);
    (code, String::from_utf8(out.stdout).unwrap(), String::from_utf8(out.stderr).unwrap())
}

fn scratch(name: &str, content: &[u8]) -> String {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::write(&path, content).unwrap();
    path.to_string_lossy().into_owned()
}

fn package(name: &str) -> Vec<u8> {
    let text = std::fs::read_to_string(format!("{}/../../examples/{name}.wye", env!("CARGO_MANIFEST_DIR"))).unwrap();
    wye_core::pack::encode(&wye_types::check_source(&text).unwrap()).unwrap()
}

#[test]
fn verdicts_become_exit_codes() {
    let good = scratch("cli-05.wyep", &package("05_port_listening"));
    let (code, out, _) = chitin(&["check", &good]);
    assert_eq!(code, 0);
    assert!(out.contains("放行") && out.contains("telnet_port_open：看监听端口表；最坏"), "{out}");
    for (facts, code, word) in [("port 22 any sshd", 0, "pass"), ("port 23 any telnetd", 1, "hit"), ("# 什么都没给", 3, "stopped")] {
        let facts = scratch(&format!("cli-{word}.facts"), facts.as_bytes());
        let (got, out, err) = chitin(&["run", "--json", "--sandbox", &facts, &good]);
        assert_eq!(got, code, "{out}{err}");
        assert!(out.lines().count() == 1 && out.contains(&format!("\"verdict\":\"{word}\"")) && out.contains("\"admitted\":true"), "{out}");
        assert_eq!(chitin(&["run", "--sandbox", &facts, &good]).0, code);
    }
}

fn fix_package(name: &str) -> Vec<u8> {
    let text = std::fs::read_to_string(format!("{}/../../examples/fixes/{name}.wye", env!("CARGO_MANIFEST_DIR"))).unwrap();
    wye_core::pack::encode(&wye_types::check_source(&text).unwrap()).unwrap()
}

/// 修复走 `fix`，不走 `run`；在摆出来的环境里执行不碰这台机器。
#[test]
fn a_fix_runs_only_under_fix() {
    let fix = scratch("cli-fix.wyep", &fix_package("crontab_world_writable"));
    let check = scratch("cli-fix-05.wyep", &package("05_port_listening"));
    let (code, out, _) = chitin(&["check", &fix]);
    assert!(code == 0 && out.contains("放行") && out.contains("修复") && out.contains("/etc/crontab"), "{out}");
    let open = scratch("cli-fix-open.facts", b"mode /etc/crontab 0666\n");
    // run 不执行修复。
    let (code, out, err) = chitin(&["run", "--sandbox", &open, &fix]);
    assert!(code == 2 && out.is_empty() && err.contains("是一项修复，会改东西：run 不执行它，用 chitin fix"), "{out}{err}");
    // fix 不执行检查。
    let (code, out, err) = chitin(&["fix", "--sandbox", &open, &check]);
    assert!(code == 2 && out.is_empty() && err.contains("是一项检查，不是修复"), "{out}{err}");
    for (facts, code, word, kept) in [
        ("mode /etc/crontab 0666", 0, "done", "\"kept\":[\"tighten|666|664|0|0|/etc/crontab\"],\"undone\":0,\"stuck\":[]"),
        ("mode /etc/crontab 0644", 0, "nothing", "\"kept\":[],\"undone\":0,\"stuck\":[]"),
        ("# 什么都没有", 0, "nothing", "\"kept\":[],\"undone\":0,\"stuck\":[]"),
        ("mode /etc/crontab 0666\nfrozen /etc/crontab", 3, "failed", "\"kept\":[],\"undone\":0,\"stuck\":[]"),
    ] {
        let facts = scratch(&format!("cli-fix-{word}-{}.facts", facts.len()), facts.as_bytes());
        let (got, out, err) = chitin(&["fix", "--json", "--sandbox", &facts, &fix]);
        assert_eq!(got, code, "{out}{err}");
        assert!(out.lines().count() == 1 && out.contains(&format!("\"admitted\":true,\"fix\":\"crontab_world_writable\",\"verdict\":\"{word}\"")) && out.contains(kept), "{out}");
        assert_eq!(chitin(&["fix", "--sandbox", &facts, &fix]).0, code);
    }
    // 给人看的时候印出凭据，一行一份。
    let (_, out, _) = chitin(&["fix", "--sandbox", &open, &fix]);
    assert!(out.starts_with("改了：/etc/crontab 不再让其他用户写\n  留下 1 处改动。要改回去，把下面的凭据给 chitin undo：\n    tighten|666|664|0|0|/etc/crontab\n"), "{out}");
    // 第二个动作做不成：第一个改回去，说一声。这是另一种结论（手里有回执，说的是“改回去了”），退出码和没改成一样。
    let both = scratch("cli-fix-both.wyep", &fix_package("account_files_world_writable"));
    let half = scratch("cli-fix-half.facts", b"mode /etc/passwd 0666\n");
    let (code, out, _) = chitin(&["fix", "--sandbox", &half, &both]);
    assert!(code == 3 && out.starts_with("没改成，改回去了：改不了 /etc/group 的权限，/etc/passwd 的改动改回去了\n  做了的 1 处改动已经改回去了\n"), "{out}");
    let (code, out, _) = chitin(&["fix", "--json", "--sandbox", &half, &both]);
    assert!(code == 3 && out.contains("\"verdict\":\"reverted\"") && out.contains("\"kept\":[],\"undone\":1,\"stuck\":[]"), "{out}");
    // 两处都改了：两份凭据，照动手的先后。
    let open2 = scratch("cli-fix-both.facts", b"mode /etc/passwd 0666\nmode /etc/group 0662\n");
    let (code, out, _) = chitin(&["fix", "--json", "--sandbox", &open2, &both]);
    assert!(code == 0 && out.contains("\"verdict\":\"done\"") && out.contains("\"kept\":[\"tighten|666|664|0|0|/etc/passwd\",\"tighten|662|660|0|0|/etc/group\"],\"undone\":0"), "{out}");
    // 第二种动作：凭据里多一段，是改完那一刻文件的状态改变时间（摆出来的环境里是“被动过几次”）。
    let su = scratch("cli-fix-su.wyep", &fix_package("pkexec_setuid"));
    let (code, out, _) = chitin(&["check", &su]);
    assert!(code == 0 && out.contains("会去掉 SUID、SGID 位 /usr/bin/pkexec"), "{out}");
    for (facts, code, word, kept) in [
        ("mode /usr/bin/pkexec 4755", 0, "done", "\"kept\":[\"demote|4755|755|0|0|1.000000000|/usr/bin/pkexec\"],\"undone\":0,\"stuck\":[]"),
        ("mode /usr/bin/pkexec 6755", 0, "done", "\"kept\":[\"demote|6755|755|0|0|1.000000000|/usr/bin/pkexec\"],\"undone\":0,\"stuck\":[]"),
        ("mode /usr/bin/pkexec 0755", 0, "nothing", "\"kept\":[],\"undone\":0,\"stuck\":[]"),
        ("# 没有装", 0, "nothing", "\"kept\":[],\"undone\":0,\"stuck\":[]"),
        ("mode /usr/bin/pkexec 4755\nfrozen /usr/bin/pkexec", 3, "failed", "\"kept\":[],\"undone\":0,\"stuck\":[]"),
    ] {
        let facts = scratch(&format!("cli-fix-su-{word}-{}.facts", facts.len()), facts.as_bytes());
        let (got, out, err) = chitin(&["fix", "--json", "--sandbox", &facts, &su]);
        assert_eq!(got, code, "{out}{err}");
        assert!(out.lines().count() == 1 && out.contains(&format!("\"admitted\":true,\"fix\":\"pkexec_setuid\",\"verdict\":\"{word}\"")) && out.contains(kept), "{out}");
    }
    // 坏的程序包照样是 4；凭据不像凭据是 2。
    let mut bytes = fix_package("crontab_world_writable");
    bytes.pop();
    let cut = scratch("cli-fix-cut.wyep", &bytes);
    assert_eq!(chitin(&["fix", "--sandbox", &open, &cut]).0, 4);
    for args in [&["fix"][..], &["fix", "--sandbox", &open], &["fix", "--sandbox", &open, &fix, &fix], &["undo"], &["undo", "chmod 777 /etc/crontab"], &["undo", "tighten|666|664|0|0|/etc/../etc/crontab"], &["undo", "tighten|664|666|0|0|/etc/crontab"], &["undo", "demote|4755|755|0|0|/usr/bin/pkexec"], &["undo", "demote|755|4755|0|0|1.000000000|/usr/bin/pkexec"], &["undo", "tighten|666|664|0|0|1.000000000|/etc/crontab"], &["undo", "demote|4777|775|0|0|1.000000000|/usr/bin/pkexec"]] {
        let (code, out, err) = chitin(args);
        assert!(code == 2 && out.is_empty() && !err.is_empty(), "{args:?}: {code} {out}{err}");
    }
}

#[test]
fn a_bad_package_is_refused_with_code_four() {
    let mut bytes = package("05_port_listening");
    let nothing = scratch("cli-nothing.facts", b"ports");
    // 契约里的 ports 改掉之后，程序看了没有声明的东西。
    let mut program = wye_core::pack::decode(&bytes).unwrap();
    program.contract.ports = None;
    let undeclared = scratch("cli-undeclared.wyep", &wye_core::pack::encode(&program).unwrap());
    let last = bytes.len() - 1;
    bytes.truncate(last);
    let cut = scratch("cli-cut.wyep", &bytes);
    let source = scratch("cli-source.wyep", b"check t() -> Finding budget steps 1 total { Finding::pass() }");
    for bad in [&undeclared, &cut, &source] {
        assert_eq!(chitin(&["check", bad]).0, 4);
        let (code, out, err) = chitin(&["run", "--sandbox", &nothing, bad]);
        assert!(code == 4 && out.is_empty() && !err.is_empty(), "{out}{err}");
        assert!(chitin(&["run", "--json", "--sandbox", &nothing, bad]).1.contains("\"admitted\":false,\"reason\":"));
    }
}

#[test]
fn bad_usage_is_exit_code_two() {
    let good = scratch("cli-usage.wyep", &package("01_file_exists"));
    for args in [&[][..], &["check"], &["what"], &["check", "--nope", &good], &["check", "no-such-file"], &["run", "--sandbox"], &["run", "--sandbox", "no-such-file", &good], &["run", "--sandbox", "a", "--facts", "b", &good], &["run", &good, &good]] {
        let (code, out, err) = chitin(args);
        assert!(code == 2 && out.is_empty() && !err.is_empty(), "{args:?}: {code} {out}{err}");
    }
    assert_eq!((chitin(&["--version"]).0, chitin(&["--help"]).0), (0, 0));
}
