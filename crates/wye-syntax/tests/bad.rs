//! 故意写错的用例：每个都要被拒，而且报在正确的行和列上。
//!
//! `tests/bad/*.wye` 的第一行是 `// 期望 行:列 报错里应该出现的一段话`。
//! 期望的行列是对着源文件数出来的，不是从解析器的输出里抄回来的。

use std::path::Path;

use wye_syntax::{parse, Source};

#[test]
fn every_bad_case_is_rejected_at_the_right_place() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/bad");
    let mut names: Vec<_> = std::fs::read_dir(&dir).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "wye")).collect();
    names.sort();
    assert!(names.len() >= 30, "only {} bad cases found in {}", names.len(), dir.display());
    let mut wrong = Vec::new();
    for path in &names {
        let name = path.file_name().unwrap().to_string_lossy();
        let text = std::fs::read_to_string(path).unwrap();
        let header = text.lines().next().unwrap_or("");
        let mut parts = header.strip_prefix("// 期望 ").unwrap_or_else(|| panic!("{name}: first line must be `// 期望 行:列 文字`")).splitn(2, ' ');
        let (want_pos, want_text) = (parts.next().unwrap(), parts.next().unwrap_or("").trim());
        match parse(&text) {
            Ok(_) => wrong.push(format!("{name}: 应该被拒，却通过了")),
            Err(diag) => {
                let src = Source::new(&text);
                let pos = src.pos(diag.span.start);
                let got_pos = format!("{}:{}", pos.line, pos.col);
                let said = format!("{}\n{}", diag.msg, diag.hint.as_deref().unwrap_or(""));
                if got_pos != want_pos || !said.contains(want_text) {
                    wrong.push(format!("{name}: 期望 {want_pos}「{want_text}」，实际 {got_pos}「{}」", said.replace('\n', " / ")));
                }
                // 渲染不能崩，而且要把出错的那一行印出来。
                let shown = diag.render(&src, &name);
                assert!(shown.contains(&format!("{name}:{got_pos}")) && shown.contains('^'), "{shown}");
            }
        }
    }
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
}
