//! Wye 前端的第二层：类型检查。
//!
//! 输入是语法树，输出是核心表示（`wye_core::ir`）：名字都解析好了，类型都写明了。
//! 这一层拦的是：
//! - 调用了标准库和文件里自己定义的函数以外的东西；
//! - 函数调用了自己（直接的、绕一圈的都算）、定义了却没有用、收的或交的不是数据；
//! - 类型对不上；
//! - 算出来的值被丢掉、变量拿到值却没用过；
//! - `match` 没有把每种情况写到、`let` 的模式不一定对得上；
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

pub use check::check;

/// 解析加类型检查，两步在同一条自己开的线程上做完。
pub fn check_source(text: &str) -> Result<wye_core::ir::Program, wye_syntax::Diag> {
    wye_syntax::stack::on_own_stack(|| check(&wye_syntax::parse(text)?))
}
