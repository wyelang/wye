//! Wye 前端的第四层：终止与预算。
//!
//! 前三层保证了程序只能碰契约里写的东西。这一层核对的是契约里剩下的三项：
//!
//! - `budget steps N`：算出这项检查最坏要多少步（一步是什么，见 `wye_core::cost`），它不能超过 N。
//! - `budget bytes N`：各次读取的 `max:` 加起来不能超过 N。
//! - `total`：不崩溃、一定终止。每个循环都要算得出最多转多少圈；除数不能是 0；算术不能溢出。
//!
//! 三项都必须写（不读文件的检查不用写 `bytes`）：契约是给人签字用的，签的时候要看得到这项检查最多花多少。
//! 预算可以比算出来的最坏情况宽，宽多少由政策去卡。
//!
//! 这里算的是上界，不是实际花多少：每个分支都当作会走到，每个循环都当作转满。
//! 解释器执行时照同一张价目表数步数，超了就停；所以这个上界即使算错了，预算也不会被突破——
//! 算错的后果是一项检查在节点上被掐断、报“查不了”，不是失控。
//!
//! ```
//! let text = "check f() -> Finding stats \"/etc/ld.so.preload\" budget steps 100 total {
//!     if fs::exists(\"/etc/ld.so.preload\") { Finding::hit(\"存在\") } else { Finding::pass() }
//! }";
//! let (_, card, bounds) = wye_bounds::check_source(text, None).unwrap();
//! // if、调用、路径各一步，看一次文件属性 64 步，再加上最贵的那个分支 2 步。
//! assert_eq!((bounds.steps(), bounds.bytes()), (69, 0));
//! assert_eq!(wye_bounds::line(&card, &bounds), "看属性 /etc/ld.so.preload；2 种结论；最坏 69 步（预算 100）；不读文件；一定终止");
//! // 预算给少了，过不了。
//! let tight = text.replace("steps 100", "steps 68");
//! assert_eq!(wye_bounds::check_source(&tight, None).unwrap_err().msg, "最坏要 69 步，契约只给了 68 步");
//! ```

mod bounds;
mod form;
mod linear;
mod trust;
mod value;

pub use bounds::{functions, functions_on_this_stack, measure, measure_on_this_stack, prove, prove_on_this_stack, Measured};
pub use trust::trust;

use wye_core::ir::{At, Program};
use wye_perms::card::{size, thousands};
use wye_perms::{Card, Policy};
use wye_syntax::{Diag, Find, Sources, Span};

/// 核对过的上限。只能从 [`check`] 里拿到：拿得到，说明最坏情况不超过契约里的预算。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bounds {
    steps: u64,
    bytes: u64,
    arrays: u64,
    budget_steps: u64,
    budget_bytes: Option<u64>,
    indexed: bool,
    /// 有没有调用自己的函数。
    recursive: bool,
}

impl Bounds {
    /// 最坏要这么多步。
    pub fn steps(&self) -> u64 {
        self.steps
    }

    /// 最多占这么多字节：读进来的文件内容，加上数组。
    pub fn bytes(&self) -> u64 {
        self.bytes
    }

    /// 其中数组占的。
    pub fn arrays(&self) -> u64 {
        self.arrays
    }

    /// 契约里给的步数预算。
    pub fn budget_steps(&self) -> u64 {
        self.budget_steps
    }

    /// 契约里给的内存预算；不读文件、不用数组的检查可以不写。
    pub fn budget_bytes(&self) -> Option<u64> {
        self.budget_bytes
    }

    /// 卡片上的那一段。
    pub fn text(&self) -> String {
        let mut out = "上限（已核对：最坏情况也不会超过）\n".to_string();
        out += &format!("  步数：最坏 {} 步，预算 {} 步\n", thousands(self.steps), thousands(self.budget_steps));
        let files = self.bytes.saturating_sub(self.arrays);
        out += &match (self.bytes, self.budget_bytes) {
            (0, None) => "  内存：不读文件\n".to_string(),
            (0, Some(budget)) => format!("  内存：不读文件，预算 {}\n", size(budget)),
            (bytes, budget) if self.arrays == 0 => format!("  内存：最多读进 {} 文件内容，预算 {}\n", size(bytes), size(budget.unwrap_or(bytes))),
            (bytes, budget) if files == 0 => format!("  内存：不读文件，数组最多占 {}，预算 {}\n", size(bytes), size(budget.unwrap_or(bytes))),
            (bytes, budget) => format!("  内存：最多读进 {} 文件内容，数组最多占 {}，预算 {}\n", size(files), size(self.arrays), size(budget.unwrap_or(bytes))),
        };
        let loops = if self.recursive { "循环都有上界，调用自己的函数最深几层、最多几遍都有上限" } else { "循环都有上界" };
        let index = if self.arrays == 0 && !self.indexed { "" } else { "，下标不会越界" };
        out += &format!("  一定终止：{loops}；不会除以零，算术不会溢出{index}\n");
        out
    }

    /// 一行话里的那一段。
    pub fn summary(&self) -> String {
        let files = self.bytes.saturating_sub(self.arrays);
        let bytes = match (self.bytes, self.budget_bytes) {
            (0, None) => "不读文件".to_string(),
            (0, Some(budget)) => format!("不读文件（预算 {}）", size(budget)),
            (bytes, budget) if self.arrays == 0 => format!("读进 {}（预算 {}）", size(bytes), size(budget.unwrap_or(bytes))),
            (bytes, budget) if files == 0 => format!("不读文件，数组 {}（预算 {}）", size(bytes), size(budget.unwrap_or(bytes))),
            (bytes, budget) => format!("读进 {}，数组 {}（预算 {}）", size(files), size(self.arrays), size(budget.unwrap_or(bytes))),
        };
        format!("最坏 {} 步（预算 {}）；{bytes}；一定终止", thousands(self.steps), thousands(self.budget_steps))
    }
}

/// 核对终止和预算。在自己开的栈上跑。
pub fn check(program: &Program) -> Result<Bounds, Diag> {
    wye_syntax::stack::on_own_stack(|| check_on_this_stack(program))
}

pub fn check_on_this_stack(program: &Program) -> Result<Bounds, Diag> {
    let Measured { steps, bytes } = measure_on_this_stack(program)?;
    let (c, name) = (&program.contract, span(program.at));
    let budget_steps = match c.steps {
        None => return Err(Diag::new(name, "契约里没有写步数预算").hint(format!("这项检查最坏要 {} 步。在契约里加上：budget steps {}", thousands(steps), literal(steps)))),
        Some(limit) if limit.value < steps => {
            return Err(Diag::new(span(limit.at), format!("最坏要 {} 步，契约只给了 {} 步", thousands(steps), thousands(limit.value))).hint(format!("把它改成 steps {}；或者让程序少做一点：把读取的 max: 调小，少套一层循环", literal(steps))));
        }
        Some(limit) => limit.value,
    };
    // 数组占的那一部分：只看程序里写了哪些数组，和走哪条路、转几圈没有关系。
    let arrays = wye_core::cost::array_bytes(program).min(bytes);
    let files = bytes - arrays;
    match c.bytes {
        None if bytes > 0 && arrays == 0 => return Err(Diag::new(name, "契约里没有写内存预算").hint(format!("这项检查最多读进 {} 文件内容。在 budget 里加上：bytes {}", size(bytes), literal(bytes)))),
        None if bytes > 0 && files == 0 => return Err(Diag::new(name, "契约里没有写内存预算").hint(format!("这项检查的数组最多占 {}。在 budget 里加上：bytes {}", size(bytes), literal(bytes)))),
        None if bytes > 0 => return Err(Diag::new(name, "契约里没有写内存预算").hint(format!("这项检查最多占 {}：读进 {} 文件内容，数组 {}。在 budget 里加上：bytes {}", size(bytes), size(files), size(arrays), literal(bytes)))),
        Some(limit) if limit.value < bytes && arrays == 0 => {
            return Err(Diag::new(span(limit.at), format!("最多要读进 {} 文件内容，契约只给了 {}", size(bytes), size(limit.value))).hint(format!("把它改成 bytes {}；或者把读取的 max: 调小。各次读取的 max: 是加起来算的，在循环里读的按圈数算", literal(bytes))));
        }
        Some(limit) if limit.value < bytes && files == 0 => {
            return Err(Diag::new(span(limit.at), format!("数组最多要占 {}，契约只给了 {}", size(bytes), size(limit.value))).hint(format!("把它改成 bytes {}；或者把数组的 max: 调小。数组是按“最多几个成员”算的，程序里每提到一次算一份", literal(bytes))));
        }
        Some(limit) if limit.value < bytes => {
            return Err(Diag::new(span(limit.at), format!("最多要占 {}（读进 {} 文件内容，数组 {}），契约只给了 {}", size(bytes), size(files), size(arrays), size(limit.value))).hint(format!("把它改成 bytes {}；或者把读取的 max:、数组的 max: 调小。数组是按“最多几个成员”算的，程序里每提到一次算一份", literal(bytes))));
        }
        _ => {}
    }
    if !c.total {
        return Err(Diag::new(name, "契约里没有写 total").hint("total 的意思是：不崩溃、一定终止。这一条已经核对过了，在契约的最后加上 total"));
    }
    Ok(Bounds { steps, bytes, arrays, budget_steps, budget_bytes: c.bytes.map(|l| l.value), indexed: indexed(program), recursive: program.uses_recursion() })
}

/// 程序里有没有按下标取的地方（数组的成员，或者文字的第几个字节）。卡片和清单上“下标不会越界”那半句看它：
/// 只取文字的字节、没有数组的程序，那半句也要有。
pub(crate) fn indexed(program: &Program) -> bool {
    let mut found = false;
    wye_core::walk::exprs(program, &mut |e| found |= matches!(e.kind, wye_core::ir::ExprKind::Index(..)));
    found
}

/// 解析、类型检查、权限检查、预算检查；给了政策的话再对一遍政策。都在同一条自己开的线程上做完。
pub fn check_source(text: &str, policy: Option<&Policy>) -> Result<(Program, Card, Bounds), Diag> {
    wye_syntax::stack::on_own_stack(|| {
        let mut program = wye_types::check_source(text)?;
        let card = wye_perms::check_on_this_stack(&program)?;
        prove_on_this_stack(&mut program);
        let bounds = check_on_this_stack(&program)?;
        if let Some(policy) = policy {
            policy.check(&program.contract)?;
        }
        Ok((program, card, bounds))
    })
}

/// 同上，程序可以引入模块：`find` 按名字找模块，读进来的文件加到 `sources` 里。
///
/// 引入的函数接进程序以后，和写在程序文件里的没有两样：步数照每一处调用给的值来算，
/// 得到的核心表示里没有“模块”——把这些函数直接抄进程序文件，算出来的是同一个数。
///
/// ```
/// use wye_syntax::{Found, Sources};
/// let lib = |name: &str| (name == "text").then(|| Found { file: "text.wye".into(), text: "fn begins(a: Str, b: Str) -> Bool { a.trim().starts_with(b) }".into() });
/// let main = "use text::{begins};
/// check f() -> Finding budget steps 100 total {
///     if begins(\" ab\", \"a\") { Finding::hit(\"是\") } else { Finding::pass() }
/// }";
/// let mut sources = Sources::new("f.wye", main);
/// let (_, _, with_module) = wye_bounds::check_sources(&mut sources, &lib, None).unwrap();
/// let flat = main.replace("use text::{begins};", "fn begins(a: Str, b: Str) -> Bool { a.trim().starts_with(b) }");
/// let (_, _, written_here) = wye_bounds::check_source(&flat, None).unwrap();
/// assert_eq!(with_module.steps(), written_here.steps());
/// // 没有模块可用的地方（`check_source`），写了 use 就是错。
/// assert_eq!(wye_bounds::check_source(main, None).unwrap_err().msg, "找不到模块 `text`");
/// ```
pub fn check_sources(sources: &mut Sources, find: Find, policy: Option<&Policy>) -> Result<(Program, Card, Bounds), Diag> {
    wye_syntax::stack::on_own_stack(|| {
        let mut program = wye_types::check_sources(sources, find)?;
        let card = wye_perms::check_on_this_stack(&program)?;
        prove_on_this_stack(&mut program);
        let bounds = check_on_this_stack(&program)?;
        if let Some(policy) = policy {
            policy.check(&program.contract)?;
        }
        Ok((program, card, bounds))
    })
}

/// 整张卡片：权限那一层核对过的部分，接上这一层核对过的上限。
pub fn card(card: &Card, bounds: &Bounds) -> String {
    let mut out = format!("{}\n{}", card.head(), bounds.text());
    // 用了公理的探针：上面核对的只是探针自己的那一部分。
    if !card.axioms().is_empty() {
        out += "  公理不在里面：它们的步数是照程序里写的数记的；外面的代码实际花多少、会不会停，这里核对不了\n";
    }
    out
}

/// 一行话的版本。
pub fn line(card: &Card, bounds: &Bounds) -> String {
    let trusted = if card.axioms().is_empty() { "" } else { "（公理照写的数记）" };
    format!("{}；{}{trusted}", card.summary(), bounds.summary())
}

fn span(at: At) -> Span {
    Span { start: at.start, end: at.end }
}

/// 数字在源程序里的写法：整 K、整 M 的写成 256K、2M，别的加下划线分组。
fn literal(n: u64) -> String {
    match [(1u64 << 20, "M"), (1 << 10, "K")].iter().find(|(unit, _)| n >= *unit && n % unit == 0) {
        Some((unit, name)) => format!("{}{name}", n / unit),
        None => thousands(n).replace(',', "_"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numbers_are_written_the_way_the_language_reads_them() {
        assert_eq!([0, 69, 1000, 1024, 20_000, 262_144, 4_194_304, 4_194_305].map(literal), ["0", "69", "1_000", "1K", "20_000", "256K", "4M", "4_194_305"]);
    }
}
