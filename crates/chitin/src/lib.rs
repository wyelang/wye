//! 几丁（Chitin）：节点上的检查器。
//!
//! 节点收到的是一个程序包（`wye_core::pack`）。写它的前端不可信：它可能有错，也可能被人换过。
//! 几丁把前端说过的话全部重新核对一遍，核对完才给出一个 [`Admitted`]；解释器只收 `Admitted`，别的一概不跑。
//!
//! 核对四件事，一层接一层，后一层用得着前一层的结论：
//!
//! 1. 类型（`types`）：每个表达式上写的类型都对；变量先声明后用、出了花括号就不能再用；`match` 写全了；算出来的值没有被悄悄丢掉。
//! 2. 权限（`perms`）：程序碰的文件和事实来源，和契约里写的一样多；结论只有写死的那几种。
//! 3. 终止和预算（`bounds`）：每个循环都有上界，不会除以零，算术不会溢出；最坏的步数和读进的字节数不超过契约里的预算。
//!
//! 几丁不依赖前端的任何代码，和它共用的只有 `wye-core`：类型和程序的定义、标准库的表、价目表、路径和说明的规矩、包的读法。
//! 那几样是语言本身的定义，不是谁的结论。
//!
//! 几丁不管的事：程序写得好不好。变量拿了没用、`else` 永远走不到，这些前端会拒，几丁不管——它们不影响上面那几条保证。
//! 也不管契约该不该批（政策和人的事）、包是谁发的（签名的事）。
//!
//! ```
//! # fn package() -> Vec<u8> {
//! #     let text = "check f() -> Finding stats \"/etc/ld.so.preload\" budget steps 100 total {
//! #         if fs::exists(\"/etc/ld.so.preload\") { Finding::hit(\"存在\") } else { Finding::pass() } }";
//! #     wye_core::pack::encode(&wye_types::check_source(text).unwrap()).unwrap()
//! # }
//! let bytes = package();
//! let admitted = chitin::admit(&bytes).unwrap();
//! assert_eq!((admitted.steps(), admitted.bytes()), (69, 0));
//! // 改掉一个字节：要么读不出来，要么过不了核对，要么就是另一个同样守规矩的程序。
//! assert!(chitin::admit(&bytes[..bytes.len() - 1]).is_err());
//! ```

mod bounds;
mod proof;
mod cover;
mod once;
mod perms;
pub mod stack;
mod types;

use std::fmt;

use wye_core::ir::Program;
use wye_core::pack;

/// 哪一层拒的。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Layer {
    /// 这串字节不是一个程序包。
    Format,
    Types,
    Perms,
    Bounds,
    /// 不是包的问题：开不了干活的线程。
    Env,
}

/// 几丁不放行，以及为什么。
///
/// 正常情况下没有人会看到它：前端放行的程序几丁都放行。看到了，说明包坏了、被改过，或者前端有错。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refusal {
    pub layer: Layer,
    pub msg: String,
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let layer = match self.layer {
            Layer::Format => "格式",
            Layer::Types => "类型",
            Layer::Perms => "权限",
            Layer::Bounds => "预算",
            Layer::Env => "环境",
        };
        write!(f, "几丁不放行（{layer}）：{}", self.msg)
    }
}

/// 核对过的程序。只能从 [`admit`] 和 [`check`] 里拿到，拿到以后不能改。
#[derive(Debug)]
pub struct Admitted {
    program: Program,
    steps: u64,
    bytes: u64,
    deep: u32,
}

impl Admitted {
    pub fn program(&self) -> &Program {
        &self.program
    }

    /// 最坏要这么多步。
    pub fn steps(&self) -> u64 {
        self.steps
    }

    /// 最多读进这么多字节的文件内容。
    pub fn bytes(&self) -> u64 {
        self.bytes
    }

    /// 执行的时候最深套几层（[`wye_core::expand::Size::deep`]）。只有用了调用自己的函数的探针才会比程序包的嵌套上限深；
    /// 执行它的一方照这个数留栈。
    pub fn deep(&self) -> u32 {
        self.deep
    }
}

/// 收下一个程序包，从头核对。在自己开的栈上跑，调用方的栈有多大都不会崩。
pub fn admit(package: &[u8]) -> Result<Admitted, Refusal> {
    stack::on_own_stack(|| admit_on_this_stack(package)).unwrap_or_else(|e| Err(Refusal { layer: Layer::Env, msg: e }))
}

/// 核对一个已经读出来的程序。
pub fn check(program: Program) -> Result<Admitted, Refusal> {
    stack::on_own_stack(|| check_on_this_stack(program)).unwrap_or_else(|e| Err(Refusal { layer: Layer::Env, msg: e }))
}

/// 就在当前线程的栈上做。只有确定栈够大时才直接用它。
pub fn admit_on_this_stack(package: &[u8]) -> Result<Admitted, Refusal> {
    let program = pack::decode(package).map_err(|e| Refusal { layer: Layer::Format, msg: e.to_string() })?;
    check_on_this_stack(program)
}

pub fn check_on_this_stack(program: Program) -> Result<Admitted, Refusal> {
    let refuse = |layer| move |msg| Refusal { layer, msg };
    types::check(&program).map_err(refuse(Layer::Types))?;
    perms::check(&program).map_err(refuse(Layer::Perms))?;
    let (steps, bytes) = bounds::check(&program).map_err(refuse(Layer::Bounds))?;
    // 类型那一层已经照同一份规矩核对过大小，这里只是把数取出来。
    let deep = wye_core::expand::check(&program).map_err(|(_, e)| Refusal { layer: Layer::Types, msg: e.msg })?.deep;
    Ok(Admitted { program, steps, bytes, deep })
}
