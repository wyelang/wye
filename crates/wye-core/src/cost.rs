//! 价目表：一步是什么，一项检查最多能看到多少东西。
//!
//! 前端用它算最坏情况（`wye-bounds`），几丁照着它重算一遍（`chitin`），解释器执行时照着它数（`chitin-run`）——三方用的是同一张表。
//! 表上的数字一旦下发就不能随便改：改小了，已经签过字的检查可能超预算；改大了，算出来的上界就不再是上界。
//!
//! **一步**：
//!
//! - 求值一个表达式节点、执行一条语句、循环转一圈、试一个模式节点，各算 1 步。
//!   块本身（一对花括号）不算，里面的东西照算。
//! - 扫文字的另外按字节收费，每 [`GRAIN`] 字节 1 步，不足的算 1 步（一个字节都没有就不收）：
//!   - 标准库里要扫文字的函数（[`crate::stdlib::Func::scans`]），按参数里各段文字的长度加起来算；
//!     `Seq.nth` 按这串值背后那段文字的长度算；
//!   - `for` 遍历一串从文字里切出来的值：直接写 `for x in t.lines()`（或 `t.split(…)`）时，切的那一遍
//!     调用时已经收过；遍历的是存起来的值（比如 `let ls = t.lines(); for x in ls`），每次遍历再按那段文字的长度收一次；
//!   - 两段文字比 `==` / `!=`，按两段的长度加起来算；
//!   - 拿值去对一个字符串模式，按模式里那段文字的长度算；
//!   - `fs::read`，按实际读进来的字节数算；`fs::read_dir` 按各个文件读进来的字节数加起来算。
//! - 碰系统的函数（[`crate::stdlib::Func::needs`]；动手的 `fs::tighten`、`fs::demote` 也在里面），每次另加 [`SYSTEM`] 步；`fs::read_dir` 每碰到一个文件再加 [`SYSTEM`] 步。
//! - `Seq.collect` 每收进一项另加 1 步（最多 `max:` 项）。
//!
//! **内存**：读进来的文件内容按 `max:` 算；数组另算（[`array_bytes`]）：每个放着数组的变量、每处交出数组的式子，
//! 各按装满算一份，加起来。和循环转多少圈无关——同一个变量、同一处式子，同一时刻手里只有一份。
//!
//! 这样“步数”和真正花的时间大致成正比：一步要么是解释器的一个动作，要么是扫过 64 字节。
//! 解释器里扫文字的实现必须是线性的（找子串不能用“每个位置都比一遍”的写法）。

use crate::ir::{ExprKind, Program};
use crate::ty::Ty;

/// 扫过这么多字节的文字算一步。
pub const GRAIN: u64 = 64;

/// 碰一次系统（读文件、看文件属性、取端口表或进程表）另加这么多步。
pub const SYSTEM: u64 = 64;

/// 监听端口表最多这么多项。节点上的表比这长时，解释器要让检查以“查不了”结束，不能悄悄截短。
pub const MAX_LISTENERS: u64 = 1024;

/// 进程表最多这么多项。超过时的处理同上。
pub const MAX_PROCS: u64 = 4096;

/// 一个目录最多这么多项（文件、子目录、链接都算）。更多时 `fs::read_dir` 给出 `TooBig`，不会只给一部分。
pub const MAX_FILES: u64 = 256;

/// 文件名最长这么多字节（Linux 的上限）。
pub const MAX_FILE_NAME: u64 = 255;

/// 端口表、进程表里的名字最长这么多字节，更长的由解释器截到这么长。
pub const MAX_NAME: u64 = 64;

/// 探针最多这么多个参数，每个最长这么多字节。
pub const MAX_PARAMS: usize = 8;
pub const MAX_INPUT: u64 = 1 << 20;

/// `Listener.port` 的范围是 0 到它。
pub const MAX_PORT: i64 = 65_535;

/// `fs::mode` 给出的权限位的范围是 0 到它（十二个权限位）。
pub const MAX_MODE: i64 = 0o7777;

/// `Proc.pid` 的范围是 0 到它。
pub const MAX_PID: i64 = i32::MAX as i64;

/// 数组里一个成员占多少字节。照编译成机器码时的占法算：数字、布尔、出错的种类一格 8 字节；字节（`Byte`）就是 1 字节；
/// 文字是“从哪里起、多长”两格（内容还在读进来的那段文字里，不另占）；`Option`、`Result` 多一格记是哪一种；元组是各成员加起来；
/// 自己定义的类型是各成员加起来（不止一种情况的取最宽的一种），再多一格：不止一种情况的拿它记是哪一种；
/// 只有一种情况的也加——机器码里用不着这一格，可是不加的话，三十二个只有一个成员的类型一个套一个，
/// 账上还是 8 字节，解释器里却是三十二块内存。加了以后每套一层账上多 8 字节，账和解释器实际占的还是差一个固定的倍数。
pub fn width(ty: &Ty) -> u64 {
    match ty {
        Ty::Str => 16,
        // 字节只能当缓冲区的成员，挨着摆。
        Ty::Byte => 1,
        Ty::Option(t) => width(t).saturating_add(8),
        Ty::Result(t, e) => width(t).max(width(e)).saturating_add(8),
        Ty::Tuple(items) => items.iter().map(width).fold(0, u64::saturating_add),
        // 自己定义的类型：各个成员加起来（不止一种情况的，取最宽的那种），再多一格。
        Ty::Def(d) => d.variants().iter().map(|v| v.fields.iter().map(width).fold(0, u64::saturating_add)).max().unwrap_or(0).saturating_add(8),
        _ => 8,
    }
}

/// 这种类型的一个值里，数组一共最多占多少字节。
pub fn held(ty: &Ty) -> u64 {
    match ty {
        Ty::Array(item, max) => u64::from(*max).saturating_mul(width(item)),
        Ty::Option(t) | Ty::Seq(t) => held(t),
        Ty::Result(t, e) => held(t).saturating_add(held(e)),
        Ty::Tuple(items) => items.iter().map(held).fold(0, u64::saturating_add),
        _ => 0,
    }
}

/// 程序里的数组一共最多占多少字节：每个变量一份，每个表达式一份（读变量的那种不算——它手里的就是变量里放着的那一份）。
///
/// 为什么这就够了：任何时刻还活着的数组，要么放在某个变量里，要么是某个表达式刚算出来、还没交给上一层的值。
/// 不调用自己的函数同一时刻只在跑一次，同一个变量、同一个表达式同一时刻只有一个值；放数组的变量不可变的，读出来的值活不过变量自己；
/// 可变的（缓冲区）不能整个读出来，只能一个一个取，地方就是变量自己的那一份：上限乘一个成员的宽度。
///
/// 调用自己的函数同一时刻最多有 [`crate::ir::Function::levels`] 层在跑，每层各有一份：它自己的变量、
/// 它函数体里的表达式，都乘上这个层数。（它调用的别的函数不乘：那些函数跑完才回来，同一时刻还是只有一份。）
///
/// 外面给的、探针往里写的缓冲区（S26，[`Program::outs`]）也算一份：地方是调用探针的一方出的，但是是为这一次调用出的。
///
/// 借来的缓冲区（S26，函数的参数里可变的那种）不算：东西是调用的一方的，已经在它那里算过一份，借多少层都是同一份。
pub fn array_bytes(p: &Program) -> u64 {
    let mut total = 0u64;
    // 每个变量同一时刻最多有几份：程序体的是 1，函数的看它会不会调用自己。
    let mut copies = vec![1u64; p.locals.len()];
    if let Some(starts) = p.starts() {
        for (f, start) in p.funcs.iter().zip(starts) {
            let levels = f.levels().unwrap_or(1);
            copies.iter_mut().skip(start as usize).take(f.locals as usize).for_each(|n| *n = levels);
            let params = p.locals.iter().zip(&mut copies).skip(start as usize).take(f.params as usize);
            params.filter(|(l, _)| l.is_buffer()).for_each(|(_, n)| *n = 0);
        }
    }
    for (l, n) in p.locals.iter().zip(copies) {
        total = total.saturating_add(held(&l.ty).saturating_mul(n));
    }
    let mut of = |body: &crate::ir::Block, levels: u64| {
        crate::walk::exprs_in(body, &mut |e| {
            // 缓冲区开头的那个空数组里什么都没有：地方算在放它的变量名下。
            if !matches!(&e.kind, ExprKind::Local(_) | ExprKind::Lend(_)) && !matches!(&e.kind, ExprKind::Array(items) if items.is_empty()) {
                total = total.saturating_add(held(&e.ty).saturating_mul(levels));
            }
        });
    };
    // 次数用完以后交出的值是函数的返回类型，里面不会有数组。
    p.funcs.iter().for_each(|f| of(&f.body, f.levels().unwrap_or(1)));
    of(&p.body, 1);
    total
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn what_an_array_weighs() {
        assert_eq!(width(&Ty::Int), 8);
        assert_eq!(width(&Ty::Str), 16);
        assert_eq!(width(&Ty::option(Ty::Tuple(vec![Ty::Str, Ty::Int]))), 32);
        assert_eq!(width(&Ty::result(Ty::Str, Ty::FsError)), 24);
        assert_eq!(held(&Ty::array(Ty::Str, 8)), 128);
        assert_eq!(held(&Ty::option(Ty::array(Ty::Int, 3))), 24);
        assert_eq!(held(&Ty::Tuple(vec![Ty::array(Ty::Int, 3), Ty::Str, Ty::array(Ty::Str, 2)])), 56);
        assert_eq!(held(&Ty::option(Ty::Str)), 0);
        use crate::ty::{TypeDef, VariantDef};
        let v = |fields: Vec<Ty>| VariantDef { name: String::new(), fields, names: Vec::new() };
        let token = Ty::def(TypeDef::new(0, "", true, vec![v(vec![Ty::Int, Ty::Str])]).unwrap());
        let lex = Ty::def(TypeDef::new(1, "", false, vec![v(vec![token.clone()]), v(vec![Ty::Int]), v(Vec::new())]).unwrap());
        assert_eq!((width(&token), width(&lex), width(&Ty::option(lex.clone())), held(&lex)), (32, 40, 48, 0));
        assert_eq!(held(&Ty::array(lex, 4)), 160);
        // 只有一个成员的类型一个套一个：每套一层多一格，不会套了多少层账上还是那么多。
        let mut chain = Ty::def(TypeDef::new(0, "", true, vec![v(vec![Ty::Int])]).unwrap());
        for id in 1..32 {
            chain = Ty::def(TypeDef::new(id, "", true, vec![v(vec![chain])]).unwrap());
        }
        assert_eq!(width(&chain), 8 + 32 * 8);
    }
}
