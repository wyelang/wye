//! Wye 前端的第一层：词法、语法、语法树、报错。
//!
//! ```
//! let file = wye_syntax::parse("check f() -> Finding total { Finding::pass() }").unwrap();
//! assert_eq!(file.check.name.name, "f");
//! ```
//!
//! 这一层只管“写得合不合语法”。程序有没有越权、会不会停、超不超预算，是后面几层和几丁的事。

pub mod ast;
pub mod diag;
pub mod dump;
pub mod lexer;
pub mod modules;
pub mod parser;
pub mod span;
pub mod stack;

pub use diag::Diag;
pub use modules::{Find, Found};
pub use parser::{parse, parse_any, parse_module};
pub use span::{Pos, Source, Sources, Span};
