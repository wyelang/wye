//! 语法和类型都没问题、但权限检查（或政策）应该拦住的用例：每个都要被拒，而且报在正确的行和列上。
//!
//! - `tests/bad/*.wye`：权限检查该拦住的。
//! - `tests/policy/*.wye`：权限检查能过（程序没有超出契约），但契约超出了 `examples/sample.policy`。
//!
//! 第一行是 `// 期望 行:列 报错里应该出现的一段话`。行列是写用例时指明“这个错该报在哪个词上”、
//! 再对着源文件算出来的，不是从检查器的输出里抄回来的。

use std::path::Path;

use wye_perms::Policy;
use wye_syntax::{Diag, Source};

fn sample_policy() -> Policy {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/sample.policy");
    Policy::parse(&std::fs::read_to_string(path).unwrap()).unwrap()
}

/// 跑完 `dir` 里的每个用例。`judge` 拿到通过了前两层的程序，给出这一层的报错（没有报错就是用例写错了）。
fn run(dir: &str, at_least: usize, judge: impl Fn(&str, &wye_core::ir::Program) -> Result<(), Diag>) {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests").join(dir);
    let mut names: Vec<_> = std::fs::read_dir(&dir).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "wye")).collect();
    names.sort();
    assert!(names.len() >= at_least, "only {} cases found in {}", names.len(), dir.display());
    let mut wrong = Vec::new();
    for path in &names {
        let name = path.file_name().unwrap().to_string_lossy();
        let text = std::fs::read_to_string(path).unwrap();
        let header = text.lines().next().unwrap_or("");
        let mut parts = header.strip_prefix("// 期望 ").unwrap_or_else(|| panic!("{name}: first line must be `// 期望 行:列 文字`")).splitn(2, ' ');
        let (want_pos, want_text) = (parts.next().unwrap(), parts.next().unwrap_or("").trim());
        // 这些用例考的是这一层：语法和类型上必须是通的。
        let program = wye_types::check_source(&text).unwrap_or_else(|d| panic!("{name} 应该通过语法和类型检查：\n{}", d.render(&Source::new(&text), &name)));
        match judge(&name, &program) {
            Ok(()) => wrong.push(format!("{name}: 应该被拒，却通过了")),
            Err(diag) => {
                let src = Source::new(&text);
                let pos = src.pos(diag.span.start);
                let got_pos = format!("{}:{}", pos.line, pos.col);
                let said = format!("{}\n{}", diag.msg, diag.hint.as_deref().unwrap_or(""));
                if got_pos != want_pos || !said.contains(want_text) {
                    wrong.push(format!("{name}: 期望 {want_pos}「{want_text}」，实际 {got_pos}「{}」", said.replace('\n', " / ")));
                }
                let shown = diag.render(&src, &name);
                assert!(shown.contains(&format!("{name}:{got_pos}")) && shown.contains('^'), "{shown}");
            }
        }
    }
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
}

#[test]
fn every_bad_case_is_rejected_at_the_right_place() {
    run("bad", 40, |_, program| wye_perms::check(program).map(|_| ()));
}

#[test]
fn every_contract_outside_the_policy_is_rejected_at_the_right_place() {
    let policy = sample_policy();
    run("policy", 11, |name, program| {
        // 程序本身是守契约的：拦住它的只能是政策。
        wye_perms::check(program).unwrap_or_else(|d| panic!("{name} 应该通过权限检查：{}", d.msg));
        policy.check(&program.contract)
    });
}
