//! 语法、类型、权限都没问题，但“终止与预算”这一层应该拦住的用例：每个都要被拒，而且报在正确的行和列上。
//!
//! 第一行是 `// 期望 行:列 报错里应该出现的一段话`。行列是写用例时指明“这个错该报在哪个词上”、
//! 再对着源文件算出来的，不是从检查器的输出里抄回来的。

use std::path::{Path, PathBuf};

use wye_perms::Policy;
use wye_syntax::Source;

fn cases(dir: &str) -> Vec<(String, String)> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join(dir);
    let mut paths: Vec<PathBuf> = std::fs::read_dir(&dir).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "wye")).collect();
    paths.sort();
    paths.into_iter().map(|p| (p.file_name().unwrap().to_string_lossy().into_owned(), std::fs::read_to_string(&p).unwrap())).collect()
}

#[test]
fn every_bad_case_is_rejected_at_the_right_place() {
    let all = cases("tests/bad");
    assert!(all.len() >= 40, "only {} cases", all.len());
    let mut wrong = Vec::new();
    for (name, text) in &all {
        let header = text.lines().next().unwrap_or("");
        let mut parts = header.strip_prefix("// 期望 ").unwrap_or_else(|| panic!("{name}: first line must be `// 期望 行:列 文字`")).splitn(2, ' ');
        let (want_pos, want_text) = (parts.next().unwrap(), parts.next().unwrap_or("").trim());
        // 这些用例考的是这一层：前三层必须是通的。
        let src = Source::new(text);
        let (mut program, _) = wye_perms::check_source(text, None).unwrap_or_else(|d| panic!("{name} 应该通过语法、类型和权限检查：\n{}", d.render(&src, name)));
        // 只看范围算不出来的地方，先找一遍别的理由（`check_source` 也是这么走的）：找了还是不行，才是这一层该拒的。
        wye_bounds::prove(&mut program).unwrap();
        match wye_bounds::check(&program) {
            Ok(bounds) => wrong.push(format!("{name}: 应该被拒，却通过了（最坏 {} 步）", bounds.steps())),
            Err(diag) => {
                let pos = src.pos(diag.span.start);
                let got_pos = format!("{}:{}", pos.line, pos.col);
                let said = format!("{}\n{}", diag.msg, diag.hint.as_deref().unwrap_or(""));
                if got_pos != want_pos || !said.contains(want_text) {
                    wrong.push(format!("{name}: 期望 {want_pos}「{want_text}」，实际 {got_pos}「{}」", said.replace('\n', " / ")));
                }
                // 每条报错都带着改法。
                assert!(diag.hint.is_some(), "{name}: 没有给改法");
                let shown = diag.render(&src, name);
                assert!(shown.contains(&format!("{name}:{got_pos}")) && shown.contains('^'), "{shown}");
                // 四层连着跑，报的是同一个错。
                assert_eq!(wye_bounds::check_source(text, None).unwrap_err(), diag, "{name}");
            }
        }
    }
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
}

/// 政策的用例放在权限那一层（政策是它的），但它们说的是“程序没毛病，只是契约超出了这个场合允许的范围”：
/// 所以四层都要过，给了政策才被拒。
#[test]
fn the_policy_cases_pass_all_four_layers_and_fail_only_the_policy() {
    let policy = Policy::parse(&std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/sample.policy")).unwrap()).unwrap();
    let all = cases("../wye-perms/tests/policy");
    assert_eq!(all.len(), 12);
    for (name, text) in &all {
        wye_bounds::check_source(text, None).unwrap_or_else(|d| panic!("{name} 应该四层都过：\n{}", d.render(&Source::new(text), name)));
        let refused = wye_bounds::check_source(text, Some(&policy)).unwrap_err();
        assert!(refused.msg.contains("政策"), "{name}: {}", refused.msg);
    }
}
