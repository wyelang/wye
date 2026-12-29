//! 把探针直接写成 x86-64 机器码。
//!
//! 只收几丁放行的程序（[`chitin::Admitted`]）。不经过 Rust，不经过汇编器和链接器：
//! 核心表示进来，出去的就是处理器执行的那些字节，每一个都是这个 crate 自己写的。
//!
//! 出来的机器码自己是完整的：除了给它的那几段文字和它自己的栈，什么内存都不碰；
//! 没有系统调用；放在内存的哪里都能跑。
//! 它最多用多少栈是编译的时候就知道的数（[`Native::stack`]）——没有递归，变量和算到一半的值都有固定的位置。
//!
//! 它往外调用的只有一种：探针里写的公理（函数体在程序外面，[`Called`]）。没有用公理的探针不调用外面的任何东西。
//! 外面的函数是信着的；它交出来的值，回来以后照契约一样一样看过才用——标记、范围、关系、文字最长多少，
//! 还有文字是不是从给它的那几段里切下来的。它自己用多少栈、碰了什么，这里管不着。
//!
//! 和写成 Rust 的那一条路（`wye-rust`）一样：不数步数（循环在结构上都是有限的，最坏多少步几丁算过了），
//! 算术照样带检查，下标取之前再比一遍。
//!
//! 只有 x86-64。交出文字的公理要至少有一个带文字的参数（交出来的文字只能是从参数里切的），别的不收。
//!
//! **这个后端没有谁核对过。** 几丁核对的是核心表示；从核心表示到机器码这一步，靠的是和解释器比：
//! `tests/same.rs` 把同一个探针、同一段文字两边各跑一遍，结果必须一样。

#![forbid(unsafe_code)]

mod asm;
mod elf;
mod lower;
mod rt;
mod show;

use chitin::Admitted;
use wye_core::ir::Program;
use wye_core::ty::Ty;

pub use elf::{executable, object, reads_input, MAX_OWN_STACK};
pub use lower::{laid, words, BROKEN, MAX_FRAME, OK, TOO_LONG};

/// 探针用到的一个外面的函数：一条公理。照 System V 的调用约定，它是
///
/// ```c
/// void wye_axiom_名字(const uint64_t *args, uint64_t *out);
/// ```
///
/// `args` 指着各个参数，一个挨一个，一共 `arg_words` 个 8 字节；`out` 指着放结果的地方，`out_words` 个 8 字节，
/// 进去之前是零。摆法和探针的结果一样（见 [`Native`]）。两个地址都在探针自己的栈上：只在这一次调用里有效，
/// 写出了界就是把探针的内存写坏。交出来的文字只能是 `args` 里某一段文字的一截（地址落在那一段里面、切在字符的边界上），
/// 或者是空的；别的地址，探针一概当作没有结果。
#[derive(Clone, Debug, PartialEq)]
pub struct Called {
    /// 公理的名字。给链接器的文件里，要找的符号是 `wye_axiom_` 加这个名字。
    pub name: String,
    pub params: Vec<Ty>,
    pub ret: Ty,
    pub arg_words: u64,
    pub out_words: u64,
    /// 机器码里调用它的地方，各是第几个字节。那里的四个字节是零，
    /// 要填上“从这四个字节的后面到那个函数有多远”（`E8` 后面的那个数）。
    pub sites: Vec<usize>,
}

/// 外面给的、探针往里写的一个缓冲区。
#[derive(Clone, Debug, PartialEq)]
pub struct Out {
    /// 程序里它叫什么。
    pub name: String,
    /// 成员是什么。`Byte` 是一个字节，别的都是整数个字。
    pub item: Ty,
    /// 最多几个。
    pub max: u32,
    /// 一共要占几个 8 字节：一个是个数，后面是成员。
    pub words: u64,
}

/// 一个探针的机器码。
///
/// 入口就是 `code` 的第一个字节，照 System V 的调用约定（Linux、macOS、BSD 上 C 的那一种）：
///
/// ```c
/// uint64_t probe(const struct { const uint8_t *ptr; uint64_t len; } *texts, uint64_t *out);
/// ```
///
/// `texts` 是探针的各段文字，和参数一样多；`out` 指着放结果的地方，至少 `out_words` 个 8 字节。
/// 交回来的是 [`OK`]（结果写在 `out` 里）、[`TOO_LONG`]（有一段文字比契约里写的长）、[`BROKEN`]（没有结果）。
///
/// 往外面给的缓冲区里写的探针（[`Native::outs`] 不是空的）多收一个参数：
///
/// ```c
/// uint64_t probe(texts, out, void *const *buffers);
/// ```
///
/// `buffers` 指着各个缓冲区的地址，和参数一样的先后；每个缓冲区从 8 的倍数开始，至少 [`Out::words`] 个 8 字节，
/// 互相不能重叠，也不能和 `out`、`texts` 重叠。头一个字是现在有几个成员，探针一进来先把它清成零；后面是成员，一个挨一个——
/// 成员是 `Byte` 的就是一个挨一个的字节。探针没有结果的那一次，里面的东西不作数。
///
/// 结果怎么摆（一个“字”是 8 个字节）：`Int`、`Bool` 一个字；`Str` 两个字，地址和字节数——
/// 地址指着给进来的文字里的一截，或者机器码后面写在程序里的文字；
/// `Option<T>` 是一个字的标记（0 是 `None`，1 是 `Some`）后面跟着 `T`；
/// `Result<T, E>` 是一个字的标记（0 是 `Ok`，1 是 `Err`）后面留出两者里宽的那个；元组是成员一个挨一个。
/// 程序自己定义的类型：struct 是成员一个挨一个；enum 是一个字的标记（是第几种情况，从 0 数，照定义里写的先后）
/// 后面留出各种情况里最宽的那一个，只有一种情况的 enum 没有标记。
/// 标记说“没有”的时候，后面的字里是什么不一定；比这一种情况用到的更靠后的字也一样。
#[derive(Clone, Debug)]
pub struct Native {
    /// 探针的名字。
    pub name: String,
    /// 机器码，写在程序里的文字跟在最后。没有用公理的探针不带重定位：原样放进一块能执行的内存就能跑。
    /// 用了公理的，调用外面的那几处（[`Called::sites`]）还空着，要接的一方填上。
    pub code: Vec<u8>,
    /// 每段文字最长多少字节。
    pub params: Vec<u64>,
    /// 外面给的、它往里写的缓冲区。多数探针没有。
    pub outs: Vec<Out>,
    /// 交出来的是什么。
    pub ret: Ty,
    pub out_words: u64,
    /// 变量和算到一半的值一共占多少字节：进去的时候在栈上一次开出来。
    pub frame: u64,
    /// 从进入口到出来，栈最多往下长多少字节：`frame` 加上存下的寄存器和几层返回地址。
    /// 外面的函数自己用的不在里面。
    pub stack: u64,
    /// 它用到的外面的函数，照程序里写的先后。没有用公理就是空的。
    pub outside: Vec<Called>,
}

/// 把一个探针写成机器码。写不了就说为什么。
pub fn compile(probe: &Admitted) -> Result<Native, String> {
    compile_typed(probe.program())
}

/// 同 [`compile`]，但收的是没有让几丁核对过的核心表示。
///
/// 只给测试用：用它造出“算术会溢出”“下标会越界”的探针，看机器码是不是停下来、而不是接着算。
/// 出来的机器码照样只碰自己的那一块内存——这一条不靠几丁，靠的是这里每次写内存之前自己比过。
#[doc(hidden)]
pub fn compile_typed(program: &Program) -> Result<Native, String> {
    let made = chitin::stack::on_own_stack(|| lower::compile(program))??;
    if program.name.is_empty() || !program.name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
        return Err(format!("探针不能叫 {:?}：名字要当符号名用", program.name));
    }
    let starts = program.starts().ok_or("函数的变量个数和变量表对不上")?;
    let mut outside = Vec::new();
    for (k, axiom) in program.axioms() {
        let params: Vec<Ty> = (starts[k]..starts[k] + axiom.params).filter_map(|id| program.locals.get(id as usize)).map(|l| l.ty.clone()).collect();
        let arg_words = params.iter().try_fold(0, |sum, ty| words(ty).map(|w| sum + w))?;
        let sites = made.outside.iter().filter(|(_, func)| *func == k).map(|(at, _)| *at).collect();
        outside.push(Called { name: axiom.name.clone(), params, out_words: words(&axiom.ret)?, ret: axiom.ret.clone(), arg_words, sites });
    }
    let mut outs = Vec::new();
    for id in program.out_ids() {
        let (Some(local), Some((item, max))) = (program.locals.get(id as usize), program.buffer(id)) else { return Err("外面给的缓冲区不在变量表里".into()) };
        outs.push(Out { name: local.name.clone(), item: item.clone(), max, words: words(&local.ty)? });
    }
    Ok(Native { name: program.name.clone(), code: made.code, params: program.params.clone(), outs, ret: program.ret.clone(), out_words: made.out_words, frame: made.frame, stack: made.stack, outside })
}

fn lay(ty: &Ty, at: &mut u64, what: &str, out: &mut String) -> Result<(), String> {
    let mut line = |at: &mut u64, text: String| {
        *out += &format!("  第 {at} 个字：{text}\n");
        *at += 1;
    };
    match ty {
        Ty::Int => line(at, format!("{what}（整数）")),
        Ty::Bool => line(at, format!("{what}（0 是 false，1 是 true）")),
        Ty::Str => {
            line(at, format!("{what}的地址"));
            line(at, format!("{what}的字节数"));
        }
        Ty::Unit | Ty::Never => {}
        Ty::Option(inner) => {
            line(at, format!("{what}有没有（0 是 None，1 是 Some）"));
            lay(inner, at, &format!("{what}里面的值"), out)?;
        }
        Ty::Result(ok, err) => {
            line(at, format!("{what}是哪一种（0 是 Ok，1 是 Err）"));
            let (start, width) = (*at, words(ok)?.max(words(err)?));
            lay(ok, at, &format!("{what}是 Ok 时里面的值"), out)?;
            *at = start;
            lay(err, at, &format!("{what}是 Err 时里面的值"), out)?;
            *at = start + width;
        }
        Ty::Tuple(items) => {
            for (i, item) in items.iter().enumerate() {
                lay(item, at, &format!("{what}的第 {i} 个成员"), out)?;
            }
        }
        Ty::Def(def) => {
            let tagged = def.variants().len() > 1;
            if tagged {
                let kinds: Vec<String> = def.variants().iter().enumerate().map(|(k, v)| format!("{k} 是 {}", v.name)).collect();
                line(at, format!("{what}是哪一种（{}）", kinds.join("，")));
            }
            let (start, mut end) = (*at, *at);
            for v in def.variants() {
                *at = start;
                for (i, field) in v.fields.iter().enumerate() {
                    let label = match v.names.get(i) {
                        Some(name) if def.record() => format!("{what}的 {name} 成员"),
                        _ if tagged => format!("{what}是 {} 时的第 {i} 个值", v.name),
                        _ => format!("{what}的第 {i} 个值"),
                    };
                    lay(field, at, &label, out)?;
                }
                end = end.max(*at);
            }
            *at = end;
        }
        other => return Err(format!("直接出机器码的后端里没有 {other} 这种值")),
    }
    Ok(())
}

/// 结果怎么摆，写成给人看的几行：第几个字里是什么。
pub fn layout(ty: &Ty) -> Result<String, String> {
    let mut out = String::new();
    lay(ty, &mut 0, "结果", &mut out)?;
    Ok(out)
}

/// 外面给的一个缓冲区怎么摆。
pub fn layout_out(out: &Out) -> Result<String, String> {
    let mut text = "  第 0 个字：现在有几个成员（探针一进来清成零）\n".to_string();
    if out.item == Ty::Byte {
        text += &format!("  从第 1 个字起：最多 {} 个字节，一个挨一个\n", out.max);
        return Ok(text);
    }
    text += &format!("  从第 1 个字起：最多 {} 个成员，每个 {} 个字：\n", out.max, words(&out.item)?);
    let mut member = String::new();
    lay(&out.item, &mut 0, "成员", &mut member)?;
    text += &member.lines().map(|l| format!("  {l}\n")).collect::<String>();
    Ok(text)
}

/// 给外面的函数的那一块（`args`）怎么摆：各个参数一个挨一个。
pub fn layout_args(params: &[Ty]) -> Result<String, String> {
    let (mut out, mut at) = (String::new(), 0);
    for (i, ty) in params.iter().enumerate() {
        lay(ty, &mut at, &format!("第 {i} 个参数"), &mut out)?;
    }
    Ok(out)
}
