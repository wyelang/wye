//! Wye 前端的第三层：权限。
//!
//! 前两层保证了程序只能调用标准库里有的函数。这一层核对的是：**程序用到的，和契约声明的，一样多**。
//!
//! - 碰系统的函数只有五个（`wye_core::stdlib::Need`）。每次调用，契约里都要有对应的声明。
//! - 路径只能是字符串字面量，而且要和契约里写的一字不差。没有“拼出一个路径”这回事。
//! - 反过来也一样：契约里声明了、程序却没用到的权限，也是错。人读契约时看到的，就是程序真的要用的。
//! - 结论的说明只能是字符串字面量。所以一项检查能带出节点的信息只有“走到了哪一种结论”，
//!   而且种数有上限（`MAX_OUTCOMES`）。读到的文件内容不会出现在结论里；能带出节点的只有“走到了哪一种”。
//!
//! 通过之后得到一张卡片（[`Card`]）：这项检查能碰什么、会说什么，用固定的代码从核心表示生成，
//! 不用模型自己的描述。拿不到卡片的程序就是没通过的程序。
//!
//! 政策（[`Policy`]）是语言之外的一层：某个场合只允许多宽的契约。它只看契约，不看程序——
//! 因为这一层已经保证了程序不会超出契约。
//!
//! 这一层**不管**终止和预算：契约里的 `budget`、`total` 由下一层（`wye-bounds`）核对。
//! 所以这里的 [`check_source`] 只做到三层，卡片上的上限标着“还没有核对”；要四层都做，用 `wye_bounds::check_source`。
//!
//! ```
//! let text = "check f() -> Finding stats \"/etc/ld.so.preload\" {
//!     if fs::exists(\"/etc/ld.so.preload\") { Finding::hit(\"存在\") } else { Finding::pass() }
//! }";
//! let (_, card) = wye_perms::check_source(text, None).unwrap();
//! assert_eq!(card.line(), "看属性 /etc/ld.so.preload；2 种结论；没有声明上限");
//! // 契约里没写的文件，碰不了。
//! let sneaky = text.replace("fs::exists(\"/etc/ld.so.preload\")", "fs::exists(\"/etc/shadow\")");
//! assert!(wye_perms::check_source(&sneaky, None).unwrap_err().msg.contains("契约里没有声明"));
//! ```

pub mod card;
pub mod perms;
pub mod policy;

pub use card::{Card, Kind, Outcome};
pub use perms::{check, check_on_this_stack, functions};
pub use policy::Policy;

use wye_core::ir::Program;
use wye_syntax::{Diag, Find, Sources};

/// 解析、类型检查、权限检查；给了政策的话再对一遍政策。都在同一条自己开的线程上做完。
pub fn check_source(text: &str, policy: Option<&Policy>) -> Result<(Program, Card), Diag> {
    wye_syntax::stack::on_own_stack(|| {
        let program = wye_types::check_source(text)?;
        let card = check(&program)?;
        if let Some(policy) = policy {
            policy.check(&program.contract)?;
        }
        Ok((program, card))
    })
}

/// 同上，程序可以引入模块（见 `wye_types::check_sources`）。
/// 引入的函数接进程序以后和写在程序文件里的一样查：它们不能碰系统，也不能下结论。
pub fn check_sources(sources: &mut Sources, find: Find, policy: Option<&Policy>) -> Result<(Program, Card), Diag> {
    wye_syntax::stack::on_own_stack(|| {
        let program = wye_types::check_sources(sources, find)?;
        let card = check(&program)?;
        if let Some(policy) = policy {
            policy.check(&program.contract)?;
        }
        Ok((program, card))
    })
}
