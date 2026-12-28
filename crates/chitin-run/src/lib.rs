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
//! 修复（会改东西的程序）走另一个入口（[`fix`]），要的是能动手的系统（[`Hands`]）。[`run`] 拿到的系统没有手，
//! 碰到修复直接不跑。动手之前记下原样，真的改了才交给程序一份回执；只有程序给出“改了”，改动才留下、交出凭据，
//! 给出别的结论或者中途停下（步数用完也算），已经做的都倒着改回去。
//! 几丁核对过每份回执恰好交代一次；这里再对一遍账：结论里交代的回执，得正好是这一次做了的全部改动。
//!
//! 执行中不会崩：算术都用带检查的运算；类型核对过之后不该出现的情况，一律以“查不了”结束。

mod eval;
#[cfg(target_os = "linux")]
pub mod linux;
pub mod system;
mod value;

use std::fmt;

use chitin::Admitted;

pub use system::{Act, Change, FsFail, Hands, Listener, Proc, Sandbox, System, OTHERS_WRITE, SETID};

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

/// 修复给出的结论。说明是写死在程序里的那几句。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome<'p> {
    /// 改了。只有它会把改动留下。
    Done(&'p str),
    /// 不用改。什么都没有改。
    Nothing(&'p str),
    /// 没改成。什么都没有改。
    Failed(&'p str),
    /// 没改成：做了的改动都改回去了。
    Reverted(&'p str),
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

/// 执行完一项修复。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fixed<'p> {
    pub outcome: Result<Outcome<'p>, Stop>,
    /// 实际花了多少步。
    pub steps: u64,
    /// 实际读进了多少字节的文件内容。
    pub bytes: u64,
    /// 留下来的改动，按做的先后。只有结论是“改了”才有；拿着它们可以改回去（[`undo`]）。
    pub kept: Vec<Change>,
    /// 做了又改回去的有几处。
    pub undone: usize,
    /// 该改回去、却没能改回去的，和为什么。正常是空的。
    pub stuck: Vec<(Change, String)>,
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
    /// 探针自己定义的类型的一个值：是第几种情况（struct 只有第 0 种），和这种情况的各个成员，按定义里写的先后。
    Form(u32, Vec<Datum>),
}

/// 探针往外面给的一个缓冲区里写的东西（S26）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Filled {
    /// 成员是 `Byte` 的。
    Bytes(Vec<u8>),
    /// 成员是别的数据的。
    Items(Vec<Datum>),
}

/// 一次调用交出来的：结果，和它往各个外面给的缓冲区里写的，按参数的先后。
pub type Made = (Datum, Vec<Filled>);

/// 探针用到的公理由谁来给：照名字找到程序外面的那段代码，拿参数去调用它。
///
/// 这段代码是信着的，几丁没有看过它。解释器拿到它交出来的值，会照公理的契约再看一眼：
/// 不是说好的那种值、不在保证的范围里，这一次调用就以“查不了”结束。
pub trait Axioms {
    /// 没有这个名字的函数，或者它给不出结果，就是 `None`。
    fn call(&self, name: &str, args: &[Datum]) -> Option<Datum>;
}

impl<F: Fn(&str, &[Datum]) -> Option<Datum>> Axioms for F {
    fn call(&self, name: &str, args: &[Datum]) -> Option<Datum> {
        self(name, args)
    }
}

/// 调用一个探针：给它文字，拿回数据和花掉的步数。
///
/// 正式用的探针是生成 Rust 编进程序里的（`wye-rust`），不走这里。这里是它的参照：两边的结果必须一样。
/// 这里没有外面的代码：探针用了公理的话，走到那里就停（用 [`call_with`]）。
/// 它往外面给的缓冲区里写了什么，这里不交（用 [`fill`]）。
pub fn call(program: &Admitted, inputs: &[&str]) -> (Result<Datum, Stop>, u64) {
    only(fill(program, inputs, None))
}

fn only((made, steps): (Result<Made, Stop>, u64)) -> (Result<Datum, Stop>, u64) {
    (made.map(|(v, _)| v), steps)
}

/// 同 [`call`] 和 [`call_with`]，另外交出探针往外面给的缓冲区里写的东西。没有结果的那一次什么都不交。
pub fn fill(program: &Admitted, inputs: &[&str], axioms: Option<&(dyn Axioms + Sync)>) -> (Result<Made, Stop>, u64) {
    chitin::stack::with_stack(stack_for(program), || eval::call(program.program(), inputs, &Sandbox::default(), axioms.map(|a| a as &dyn Axioms))).unwrap_or_else(|e| (Err(Stop::Env(e)), 0))
}

/// 同上，就在当前线程的栈上调用。
pub fn fill_on_this_stack(program: &Admitted, inputs: &[&str], axioms: Option<&dyn Axioms>) -> (Result<Made, Stop>, u64) {
    eval::call(program.program(), inputs, &Sandbox::default(), axioms)
}

/// 执行这个程序要留多大的栈。平常就是 [`chitin::stack::STACK`]：它是照程序包的嵌套上限留的。
/// 用了调用自己的函数的探针（S25）执行起来可以更深（[`Admitted::deep`]），深几倍就留几倍。
/// 只是预留地址空间，用到多少才真占多少。
pub fn stack_for(program: &Admitted) -> usize {
    let times = program.deep().div_ceil(wye_core::pack::MAX_NEST).max(1);
    chitin::stack::STACK.saturating_mul(times as usize)
}

/// 不管是哪个探针，[`stack_for`] 给的数都不超过这个。一条线程上连着调用很多个探针的，照它开一次栈就行。
pub const MOST_STACK: usize = chitin::stack::STACK * (wye_core::expand::MAX_DEEP / wye_core::pack::MAX_NEST) as usize;

/// 就在当前线程的栈上调用。用了调用自己的函数的探针要的栈比平常多（[`stack_for`]），调用的一方自己留够。
pub fn call_on_this_stack(program: &Admitted, inputs: &[&str]) -> (Result<Datum, Stop>, u64) {
    only(fill_on_this_stack(program, inputs, None))
}

/// 调用一个用了公理的探针：`axioms` 给出外面的那几个函数。
pub fn call_with(program: &Admitted, inputs: &[&str], axioms: &(dyn Axioms + Sync)) -> (Result<Datum, Stop>, u64) {
    only(fill(program, inputs, Some(axioms)))
}

/// 同上，就在当前线程的栈上调用。
pub fn call_with_on_this_stack(program: &Admitted, inputs: &[&str], axioms: &dyn Axioms) -> (Result<Datum, Stop>, u64) {
    only(fill_on_this_stack(program, inputs, Some(axioms)))
}

/// 执行一项修复：会真的改 `hands` 那一侧的东西。在自己开的栈上跑。
///
/// 什么时候该执行不是这里管的：调用的一方要保证是人看过卡片、点了头的。
pub fn fix<'p>(program: &'p Admitted, hands: &mut (dyn Hands + Send)) -> Fixed<'p> {
    chitin::stack::on_own_stack(|| eval::fix(program.program(), hands)).unwrap_or_else(|e| Fixed { outcome: Err(Stop::Env(e)), steps: 0, bytes: 0, kept: Vec::new(), undone: 0, stuck: Vec::new() })
}

/// 就在当前线程的栈上执行修复。
pub fn fix_on_this_stack<'p>(program: &'p Admitted, hands: &mut dyn Hands) -> Fixed<'p> {
    eval::fix(program.program(), hands)
}

/// 把修复留下的改动改回去，后做的先改回去。交回来的是没能改回去的，和为什么。
pub fn undo(hands: &mut dyn Hands, changes: &[Change]) -> Vec<(Change, String)> {
    eval::undo(hands, changes)
}

/// 执行。在自己开的栈上跑，调用方的栈有多大都不会崩。
pub fn run<'p>(program: &'p Admitted, system: &(dyn System + Sync)) -> Ran<'p> {
    chitin::stack::on_own_stack(|| run_on_this_stack(program, system)).unwrap_or_else(|e| Ran { outcome: Err(Stop::Env(e)), steps: 0, bytes: 0 })
}

/// 就在当前线程的栈上执行。只有确定栈够大时才直接用它。
pub fn run_on_this_stack<'p>(program: &'p Admitted, system: &dyn System) -> Ran<'p> {
    eval::run(program.program(), system)
}
