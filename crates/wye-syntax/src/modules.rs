//! 把程序引入的模块读进来。
//!
//! 模块是只放函数的文件。程序在最前面写 `use 模块名::{函数名};`，模块自己也可以再引入别的模块。
//! 这里只做一件事：顺着 `use` 把提到的模块都找来、解析好，各自排到数轴上的一段（见 [`Sources`]）。
//! 名字对不对得上、引入的函数有没有、用没用到，是类型那一层的事。
//!
//! 模块只存在于写程序的这一侧。检查完以后，用到的函数和程序接成一个整体，打出来的程序包里没有“模块”：
//! 节点和几丁看到的，和把这些函数直接写在程序文件里是一样的。

use crate::ast::{Module, Use};
use crate::diag::Diag;
use crate::parser::{parse_module_on_this_stack, MAX_SOURCE};
use crate::span::{Sources, Span};

/// 一个程序，连同它引入的模块再引入的，最多提到这么多个模块。
pub const MAX_MODULES: usize = 16;

/// 找到的一个模块：给人看的文件名，和文件的内容。
pub struct Found {
    pub file: String,
    pub text: String,
}

/// 按名字找模块。名字是 `use` 后面的那个词，只由字母、数字和下划线组成，所以它指不到别的目录去。
/// 命令行的找法是“和程序同一个目录下的 `名字.wye`”；没有的返回 `None`。
pub type Find<'a> = &'a (dyn Fn(&str) -> Option<Found> + Sync);

/// 能不能当模块的名字：写得进 `use` 里的一个词，小写字母开头，只有小写字母、数字和下划线。
pub fn is_name(name: &str) -> bool {
    let word = matches!(crate::lexer::lex(name).as_deref(), Ok([first, end]) if matches!(&first.tok, crate::lexer::Tok::Ident(w) if w == name) && end.tok == crate::lexer::Tok::Eof);
    word && name.starts_with(|c: char| c.is_ascii_lowercase()) && name.chars().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_')
}

/// 什么模块都没有。不带模块的入口（`check_source` 那几个）用它。
pub fn none(_: &str) -> Option<Found> {
    None
}

/// 把 `uses` 里提到的模块，和它们自己再引入的，都读进来。读进来的文件加到 `sources` 里，报错时才印得出那一行。
///
/// 找不到的模块不在这里报：跳过它，类型那一层会报在 `use` 里的那个名字上。
/// 模块之间互相引入没有关系（同一个模块只读一次）；函数之间绕圈调用，是类型那一层拦的。
pub fn load(uses: &[Use], sources: &mut Sources, find: Find) -> Result<Vec<Module>, Diag> {
    crate::stack::on_own_stack(|| load_on_this_stack(uses, sources, find))
}

pub fn load_on_this_stack(uses: &[Use], sources: &mut Sources, find: Find) -> Result<Vec<Module>, Diag> {
    let mut out: Vec<Module> = Vec::new();
    // 问过的名字，找到没找到都算：每个只问一次。
    let mut asked: Vec<String> = Vec::new();
    let mut todo: std::collections::VecDeque<(String, Span)> = uses.iter().map(|u| (u.module.name.clone(), u.module.span)).collect();
    while let Some((name, at)) = todo.pop_front() {
        if asked.contains(&name) {
            continue;
        }
        if asked.len() == MAX_MODULES {
            return Err(Diag::new(at, format!("一个程序最多用到 {MAX_MODULES} 个模块（它引入的模块再引入的也算）")).hint("把几个小模块合成一个"));
        }
        asked.push(name.clone());
        let Some(found) = find(&name) else { continue };
        if found.text.len() > MAX_SOURCE {
            return Err(Diag::new(at, format!("模块 `{name}` 的文件有 {} 字节，超过了 {} KB 的上限", found.text.len(), MAX_SOURCE / 1024)).hint("把它拆成几个模块"));
        }
        let base = sources.add(found.file, found.text);
        let module = parse_module_on_this_stack(&name, &sources.files()[sources.files().len() - 1].text, base)?;
        todo.extend(module.uses.iter().map(|u| (u.module.name.clone(), u.module.span)));
        out.push(module);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::parse;

    fn lib(name: &str) -> Option<Found> {
        let text = match name {
            "a" => "use b::{g};\nfn f() -> Int { g() }",
            "b" => "use a::{f};\nuse c::{h};\nfn g() -> Int { 1 }\nfn k() -> Int { f() + h() }",
            "broken" => "fn f() -> Int { 1 +",
            "holds_a_check" => "check t() -> Finding total { Finding::pass() }",
            _ => return None,
        };
        Some(Found { file: format!("{name}.wye"), text: text.to_string() })
    }

    fn load_for(main: &str) -> (Result<Vec<Module>, Diag>, Sources) {
        let mut sources = Sources::new("main.wye", main);
        let file = parse(main).unwrap();
        (load(&file.uses, &mut sources, &lib), sources)
    }

    #[test]
    fn modules_are_read_once_each_and_missing_ones_are_left_to_the_type_checker() {
        let (loaded, sources) = load_for("use a::{f};\nuse missing::{x};\nuse a::{f};\ncheck t() -> Finding total { Finding::pass() }");
        let loaded = loaded.unwrap();
        // a 引入 b，b 又引入 a 和不存在的 c：a、b 各读一次。
        assert_eq!(loaded.iter().map(|m| m.name.as_str()).collect::<Vec<_>>(), ["a", "b"]);
        assert_eq!(sources.files().iter().map(|f| f.name.as_str()).collect::<Vec<_>>(), ["main.wye", "a.wye", "b.wye"]);
        // 模块里的位置是从它自己在数轴上的那一段数起的。
        let g = &loaded[1].funcs[0].name;
        let (file, pos) = sources.pos(g.span.start);
        assert_eq!((file.name.as_str(), pos.line, pos.col, g.name.as_str()), ("b.wye", 3, 4, "g"));
    }

    #[test]
    fn a_syntax_error_in_a_module_points_into_that_module() {
        let (loaded, sources) = load_for("use broken::{f};\ncheck t() -> Finding total { Finding::pass() }");
        let shown = loaded.unwrap_err().render_in(&sources);
        assert!(shown.contains("--> broken.wye:1:20") && shown.contains("fn f() -> Int { 1 +"), "{shown}");
        let (loaded, sources) = load_for("use holds_a_check::{t};\ncheck t() -> Finding total { Finding::pass() }");
        let shown = loaded.unwrap_err().render_in(&sources);
        assert!(shown.contains("模块里只能有函数，这里却是一项 check") && shown.contains("--> holds_a_check.wye:1:1"), "{shown}");
    }

    #[test]
    fn module_names_are_plain_lowercase_words() {
        for good in ["text", "ssh_config", "v2"] {
            assert!(is_name(good), "{good}");
        }
        // 数字开头、带别的符号、大写、保留字、空的，都写不进 `use` 里。
        for bad in ["", "07_ssh", "a-b", "a.b", "Text", "tEXT", "文本", "fn", "use", "check", "_x", "a b", "a/../b"] {
            assert!(!is_name(bad), "{bad}");
        }
    }

    #[test]
    fn a_program_cannot_pull_in_modules_without_end() {
        // 每个模块再引入下一个：到第 17 个名字就停。
        let chain = |name: &str| {
            let n: usize = name.strip_prefix('m')?.parse().ok()?;
            Some(Found { file: format!("{name}.wye"), text: format!("use m{}::{{f}};\nfn f() -> Int {{ 1 }}", n + 1) })
        };
        let main = "use m0::{f};\ncheck t() -> Finding total { Finding::pass() }";
        let mut sources = Sources::new("main.wye", main);
        let err = load(&parse(main).unwrap().uses, &mut sources, &chain).unwrap_err();
        assert!(err.msg.contains("最多用到 16 个模块"), "{}", err.msg);
        let (file, pos) = sources.pos(err.span.start);
        assert_eq!((file.name.as_str(), pos.line, pos.col), ("m15.wye", 1, 5));
        // 太大的模块不读。
        let big = |_: &str| Some(Found { file: "big.wye".into(), text: " ".repeat(MAX_SOURCE + 1) });
        let mut sources = Sources::new("main.wye", main);
        let err = load(&parse(main).unwrap().uses, &mut sources, &big).unwrap_err();
        assert!(err.msg.contains("超过了 64 KB 的上限") && sources.files().len() == 1, "{}", err.msg);
    }
}
