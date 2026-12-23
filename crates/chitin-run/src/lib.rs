//! 解释器：执行几丁放行的程序。
//!
//! 只收 [`chitin::Admitted`]，那个值只能从几丁手里拿到——没核对过的程序在类型上就递不进来。
//!
//! 前面几层保证的是“程序只会用契约里的路径去读文件”；路径到了系统里会发生什么，是这里的事（见 [`linux`]）：
//! 不跟符号链接，只读普通文件，诱捕端口不给程序看，表太长就说查不了、不悄悄截短。
//!
//! 预算在这里再拦一遍：照 `wye_core::cost` 那张价目表数步数，到了契约里写的数就停。
//! 所以几丁算上界的代码万一有错，后果是一项检查报“查不了”，不是失控。
//!
//! 执行中不会崩：算术都用带检查的运算；类型核对过之后不该出现的情况，一律以“查不了”结束。

mod eval;
#[cfg(target_os = "linux")]
pub mod linux;
pub mod system;
mod value;

use std::fmt;

use chitin::Admitted;

pub use system::{FsFail, Listener, Proc, Sandbox, System};

/// 程序给出的结论。说明是写死在程序里的那几句。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Finding<'p> {
    /// 没有发现问题。
    Pass,
    /// 命中。
    Hit(&'p str),
    /// 程序自己说查不了。
    Skipped(&'p str),
}

/// 没有走到结论就停下了。对外都是“查不了”。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stop {
    /// 步数到了契约里的预算。
    OutOfSteps,
    /// 读文件的额度到了契约里的预算。
    OutOfBytes,
    /// 表比上限长。截短了再查，“没发现问题”就可能是假的，所以不查。
    TableTooLong { what: &'static str, len: usize, max: u64 },
    /// 给探针的文字比它的参数上写的 `max` 长。
    InputTooLong,
    /// 节点给不出程序要看的东西。
    Unavailable(String),
    /// 算术出了范围，或者遇到了核对过的程序里不该有的情况。几丁有错才会走到这里。
    Broken(&'static str),
    /// 开不了干活的线程。
    Env(String),
}

impl fmt::Display for Stop {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Stop::OutOfSteps => f.write_str("步数用到了契约里的上限"),
            Stop::OutOfBytes => f.write_str("读文件用到了契约里的上限"),
            Stop::TableTooLong { what, len, max } => write!(f, "{what}有 {len} 项，超过了能查的 {max} 项"),
            Stop::InputTooLong => f.write_str("给的文字比参数上写的上限长"),
            Stop::Unavailable(why) => f.write_str(why),
            Stop::Broken(what) => write!(f, "检查器内部错误：{what}"),
            Stop::Env(e) => f.write_str(e),
        }
    }
}

/// 跑完一次。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ran<'p> {
    pub outcome: Result<Finding<'p>, Stop>,
    /// 实际花了多少步。
    pub steps: u64,
    /// 实际读进了多少字节的文件内容。
    pub bytes: u64,
}

/// 探针给出的一份数据。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Datum {
    Int(i64),
    Bool(bool),
    Str(String),
    None,
    Some(Box<Datum>),
    Ok(Box<Datum>),
    Err(Box<Datum>),
    Tuple(Vec<Datum>),
}

/// 调用一个探针：给它文字，拿回数据和花掉的步数。
///
/// 正式用的探针是生成 Rust 编进程序里的（`wye-rust`），不走这里。这里是它的参照：两边的结果必须一样。
pub fn call(program: &Admitted, inputs: &[&str]) -> (Result<Datum, Stop>, u64) {
    chitin::stack::on_own_stack(|| eval::call(program.program(), inputs, &Sandbox::default())).unwrap_or_else(|e| (Err(Stop::Env(e)), 0))
}

/// 就在当前线程的栈上调用。
pub fn call_on_this_stack(program: &Admitted, inputs: &[&str]) -> (Result<Datum, Stop>, u64) {
    eval::call(program.program(), inputs, &Sandbox::default())
}

/// 执行。在自己开的栈上跑，调用方的栈有多大都不会崩。
pub fn run<'p>(program: &'p Admitted, system: &(dyn System + Sync)) -> Ran<'p> {
    chitin::stack::on_own_stack(|| run_on_this_stack(program, system)).unwrap_or_else(|e| Ran { outcome: Err(Stop::Env(e)), steps: 0, bytes: 0 })
}

/// 就在当前线程的栈上执行。只有确定栈够大时才直接用它。
pub fn run_on_this_stack<'p>(program: &'p Admitted, system: &dyn System) -> Ran<'p> {
    eval::run(program.program(), system)
}
