//! Wye 的核心表示。
//!
//! 源程序里很多东西是省着写的：变量的类型、`.trim()` 到底是谁的方法、`None` 是哪一种 `Option`。
//! 核心表示把这些全部写明：每个变量有编号和类型，每次调用都指到标准库里确定的一个函数。
//! 前端（不可信）负责生成它；几丁（可信，`chitin`）只核对它，不做任何推导。
//!
//! 这个 crate 里只有定义：类型（[`ty`]）、标准库的签名和每个函数要的权限（[`stdlib`]）、程序的形状（[`ir`]）和印出来的样子（[`print`]），
//! 再加上契约里的路径和结论里的文字必须守的规矩（[`rules`]）、一步是什么（[`cost`]），以及下发给节点用的编码（[`pack`]）。

pub mod cost;
pub mod expand;
pub mod ir;
pub mod outside;
pub mod pack;
pub mod print;
pub mod rules;
pub mod sexp;
pub mod stdlib;
pub mod ty;
pub mod walk;
