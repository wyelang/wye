//! 把探针写成 Rust。
//!
//! 只收几丁放行的程序（[`chitin::Admitted`]）。出来的是一个自己就能编译的 `.rs` 文件：没有依赖，没有 `unsafe`，
//! 除了标准库里几个处理文字的方法，什么都不调用。
//!
//! 只有一种例外：探针里写了公理（`axiom fn …;`）的话，生成的代码会去调用程序外面同名的函数。
//! 那些函数要由用这个文件的程序自己给（默认在 `super::axioms` 里找，见 [`generate_with`]），文件最前面列着各该是什么样。
//! 它们是信着的，没有核对过；交出来的值每次都照公理的契约再看一眼，不守就没有结果。
//!
//! 翻译是逐句的，不做优化：核心表示里的一个块就是 Rust 的一个块，一个 `for` 就是一个 `for`。
//! 核心表示里的每个类型在 Rust 里都是 `Copy` 的（文字是 `&str`，一串值是还没切的那段文字），所以不会有“值被移走了”这种事。
//!
//! 生成的代码不数步数：循环在结构上都是有限的，最坏多少步几丁已经算过了。算术照样带检查。
//!
//! 对不对得上，靠和解释器比：`tests/same.rs` 把同一个探针两边各跑一遍，结果必须一样。

mod emit;
/// 每个生成的文件里都带着的那一小段。单独拿出来编译一遍，好直接测它。
#[cfg(test)]
#[allow(dead_code)]
mod runtime;

use chitin::Admitted;

const RUNTIME: &str = include_str!("runtime.rs");

/// 一个探针，和它写在哪个文件里（只用来写进注释）。
pub struct Source<'a> {
    pub file: &'a str,
    pub probe: &'a Admitted,
}

/// 生成的代码默认去哪里找公理。
pub const AXIOMS: &str = "super::axioms";

/// 把这几个探针写成一个 Rust 文件，一个探针一个函数。写不了就说为什么。
pub fn generate(probes: &[Source]) -> Result<String, String> {
    generate_with(probes, AXIOMS)
}

/// 同 [`generate`]。`axioms` 是生成的代码里去哪里找公理：一个模块的路径，比如 `super::axioms`、`crate::host`。
/// 探针都没有用公理的话，它用不上。
pub fn generate_with(probes: &[Source], axioms: &str) -> Result<String, String> {
    let segment = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') && !s.starts_with(|c: char| c.is_ascii_digit());
    if !axioms.split("::").all(segment) {
        return Err(format!("找公理的地方 {axioms:?} 不是一个模块的路径：写成 super::axioms 这样"));
    }
    chitin::stack::on_own_stack(|| on_this_stack(probes, axioms))?
}

fn on_this_stack(probes: &[Source], axioms: &str) -> Result<String, String> {
    let mut out = String::from("//! 由 `wye rust` 从 .wye 源文件生成。不要改这个文件：改源文件，再生成一遍。\n");
    // 用到的公理列在最前面：用这个文件的程序要给出这几个函数。同名的公理在不同的探针里得是同一个样子。
    let mut wanted: Vec<String> = Vec::new();
    for s in probes {
        for line in emit::axioms(s.probe.program())? {
            let name = |l: &str| l.split('(').next().unwrap_or_default().to_string();
            match wanted.iter().find(|w| name(w) == name(&line)) {
                Some(w) if *w != line => return Err(format!("两个探针里的公理同名、样子却不一样：{w} 和 {line}")),
                Some(_) => {}
                None => wanted.push(line),
            }
        }
    }
    if !wanted.is_empty() {
        out += &format!("//!\n//! 这个文件里的探针用了公理：程序外面的代码，没有核对过。下面这几个函数要放在 `{axioms}` 里：\n//!\n");
        for line in &wanted {
            out += &format!("//!     {line}\n");
        }
    }
    out += "\n#![allow(warnings, clippy::all)]\n#![forbid(unsafe_code)]\n\npub use rt::Refused;\n";
    let mut taken: Vec<String> = Vec::new();
    for (i, s) in probes.iter().enumerate() {
        let p = s.probe.program();
        if p.is_fix() {
            return Err(format!("{} 是一项修复，不是探针：修复由节点解释执行，不生成 Rust", p.name));
        }
        if !p.is_probe() {
            return Err(format!("{} 是一项检查，不是探针：检查由节点解释执行，不生成 Rust", p.name));
        }
        if probes[..i].iter().any(|q| q.probe.program().name == p.name) {
            return Err(format!("有两个探针都叫 {}", p.name));
        }
        // 探针自己定义的函数，名字是“探针名__函数名”：和别的探针、别的函数撞上就不写。
        for name in emit::names(p) {
            if taken.contains(&name) {
                return Err(format!("生成的 Rust 里会有两个函数都叫 {name}：给探针或者它的函数换个名字"));
            }
            taken.push(name);
        }
        out += "\n";
        out += &emit::probe(s.file, s.probe, axioms)?;
    }
    out += "\nmod rt {\n";
    for line in RUNTIME.lines() {
        out += &if line.is_empty() { "\n".to_string() } else { format!("    {line}\n") };
    }
    out += "}\n";
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::runtime::*;

    #[test]
    fn cutting_agrees_with_the_standard_library() {
        for text in ["", "\n", "a", "a\n", "a\n\nb", "a\r\nb\r\n", "\r", "a\r", "\r\n", "一\n二", ",", "a,b,,c,", ",,", "a::b:::c", "::"] {
            assert_eq!(lines(text).collect::<Vec<_>>(), text.lines().collect::<Vec<_>>(), "{text:?}");
            for sep in [",", "::", "二", "\n", "a::b:::c::::"] {
                let all: Vec<_> = text.split(sep).collect();
                assert_eq!(split(text, sep).collect::<Vec<_>>(), all, "{text:?} {sep:?}");
                for n in 0..all.len() + 2 {
                    assert_eq!(nth(split(text, sep), n as i64), all.get(n).copied());
                }
            }
            assert_eq!(split(text, "").collect::<Vec<_>>(), [text]);
            assert_eq!(nth(lines(text), -1), None);
        }
    }

    #[test]
    fn arithmetic_out_of_range_has_no_result() {
        for bad in [neg(i64::MIN), add(i64::MAX, 1), sub(i64::MIN, 1), mul(i64::MAX, 2), div(1, 0), div(i64::MIN, -1), rem(1, 0), rem(i64::MIN, -1)] {
            assert_eq!(bad, Err(Refused::Broken));
        }
        assert_eq!([neg(3), add(2, 3), sub(2, 3), mul(2, 3), div(-7, 2), rem(-7, 2)], [Ok(-3), Ok(5), Ok(-1), Ok(6), Ok(-3), Ok(-1)]);
    }
}
