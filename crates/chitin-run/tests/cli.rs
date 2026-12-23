//! 命令行 `chitin`：退出码、JSON，坏的程序包。

use std::path::Path;
use std::process::Command;

fn chitin(args: &[&str]) -> (i32, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_chitin")).args(args).output().unwrap();
    let code = out.status.code().filter(|c| (0..=4).contains(c)).unwrap_or(-1);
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
