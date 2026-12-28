//! Wye 前端的第二层：类型检查。
//!
//! 输入是语法树，输出是核心表示（`wye_core::ir`）：名字都解析好了，类型都写明了。
//! 这一层拦的是：
//! - 调用了标准库和文件里自己定义的函数以外的东西；
//! - 函数绕了一圈调用自己；直接调用自己却没有写明最深几层、最多几遍，或者不在探针里；定义了却没有用、收的或交的不是数据；
//! - 类型对不上；
//! - 算出来的值被丢掉、变量拿到值却没用过；
//! - `match` 没有把每种情况写到、`let` 的模式不一定对得上；
//! - 修复拿到的回执没有在每条路上恰好交代一次（[`once`]）；
//! - 走不到的代码、没有给出结论的检查。
//!
//! 它**不管**权限、终止和预算：`fs::read` 读的路径在不在契约里、循环有没有上界，是后面几层的事。
//!
//! ```
//! let core = wye_types::check_source("check f() -> Finding total { Finding::pass() }").unwrap();
//! assert_eq!(core.name, "f");
//! assert!(wye_types::check_source("check f() -> Finding total { net::post(\"x\") }").is_err());
//! ```

pub mod check;
pub mod exhaust;
pub mod once;

pub use check::{check, check_module, check_with, module_program};

use wye_syntax::{Diag, Find, Sources};

/// 解析加类型检查，两步在同一条自己开的线程上做完。没有模块可用：程序里写了 `use` 就报错。
pub fn check_source(text: &str) -> Result<wye_core::ir::Program, Diag> {
    wye_syntax::stack::on_own_stack(|| check(&wye_syntax::parse(text)?))
}

/// 同上，程序可以引入模块：`find` 按名字找模块，读进来的文件加到 `sources` 里（报错时印得出是哪个文件的哪一行）。
///
/// ```
/// use wye_syntax::{Found, Sources};
/// let lib = |name: &str| (name == "text").then(|| Found { file: "text.wye".into(), text: "fn twice(n: Int) -> Int { n + n }".into() });
/// let mut sources = Sources::new("t.wye", "use text::{twice};\ncheck t() -> Finding total { if twice(2) > 3 { } Finding::pass() }");
/// let core = wye_types::check_sources(&mut sources, &lib).unwrap();
/// // 用到的函数接进了程序里，名字前面带着模块名。
/// assert_eq!(core.funcs[0].name, "text::twice");
/// ```
pub fn check_sources(sources: &mut Sources, find: Find) -> Result<wye_core::ir::Program, Diag> {
    wye_syntax::stack::on_own_stack(|| {
        let file = wye_syntax::parser::parse_on_this_stack(&sources.main().text)?;
        let modules = wye_syntax::modules::load_on_this_stack(&file.uses, sources, find)?;
        check::check_with_on_this_stack(&file, &modules)
    })
}
