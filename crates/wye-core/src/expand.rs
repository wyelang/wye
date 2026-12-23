//! 把函数调用都展开以后，程序有多大、套了多少层。
//!
//! 函数只是省得把同一段代码写好几遍。核对上界时，每个调用的地方都把函数体照着这一次的参数重新算一遍；
//! 解释器执行时也是一层套一层走进去。所以展开以后的程序，要守和不用函数的程序一样的上限：
//!
//! - 套的层数不超过程序包的嵌套上限（[`MAX_NEST`]）：核对和执行都是递归的，栈就是按这个层数留的；
//! - 表达式的个数不超过 [`MAX_EXPANDED`]：不设这一条，二十个函数、每个把前一个调用两次，核对的工作量就是一百万倍。
//!
//! 没有函数的程序用不着这两条：它的层数读包时已经卡过，一个包最多 1 MB、每个表达式至少占两个字节，个数也到不了上限。
//!
//! 这是规矩，不是谁的结论：前端用它报错，几丁用同一份再核对一遍（和 `rules` 一样）。

use crate::ir::{Block, Expr, ExprKind, Iter, Pat, Program, Stmt};
use crate::pack::MAX_NEST;
use crate::rules::Problem;

/// 展开以后最多这么多个表达式。
pub const MAX_EXPANDED: u64 = 1 << 20;

/// 一段代码展开以后的大小。
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Size {
    /// 表达式的个数。
    pub nodes: u64,
    /// 最深套了几层（块、表达式、模式各算一层，和读包时数的一样）。
    pub depth: u32,
}

/// 核对整个程序。给出程序体展开以后的大小；不行的话，说是第几个函数超了（`None` 是程序体）。
///
/// 函数只能调用排在它前面的（类型那一层核对）；这里碰到不是这样的调用，就当它什么都没有调用。
pub fn check(p: &Program) -> Result<Size, (Option<usize>, Problem)> {
    let mut done: Vec<Size> = Vec::with_capacity(p.funcs.len());
    for (k, f) in p.funcs.iter().enumerate() {
        let size = measure(&f.body, &done);
        // 从程序包里读出来的函数没有名字。
        fits(size, &if f.name.is_empty() { format!("第 {k} 个函数") } else { format!("函数 `{}` ", f.name) }).map_err(|e| (Some(k), e))?;
        done.push(size);
    }
    let size = measure(&p.body, &done);
    fits(size, "程序").map_err(|e| (None, e))?;
    Ok(size)
}

fn fits(size: Size, what: &str) -> Result<(), Problem> {
    if size.depth > MAX_NEST {
        return Err(Problem { msg: format!("{what}把函数调用都展开以后套得太深：最多 {MAX_NEST} 层"), hint: "函数一层一层调用下去，层数是加起来的。少套几层花括号，或者少转几道手".into() });
    }
    if size.nodes > MAX_EXPANDED {
        return Err(Problem { msg: format!("{what}把函数调用都展开以后太大：最多 {MAX_EXPANDED} 个表达式"), hint: "每调用一次，函数体就算一遍。同一个函数不要在很多地方、一层套一层地调用".into() });
    }
    Ok(())
}

fn measure(body: &Block, done: &[Size]) -> Size {
    let mut m = Measure { done, nodes: 0 };
    let depth = m.block(body);
    Size { nodes: m.nodes, depth }
}

struct Measure<'a> {
    /// 排在前面的函数各有多大。
    done: &'a [Size],
    nodes: u64,
}

impl Measure<'_> {
    fn block(&mut self, b: &Block) -> u32 {
        let mut deep = 0;
        for s in &b.stmts {
            let d = match s {
                Stmt::Let { pat, init, else_ } => {
                    let d = depth_of(pat).max(self.expr(init));
                    d.max(else_.as_ref().map_or(0, |b| self.block(b)))
                }
                Stmt::For { pat, iter, body, .. } => {
                    let d = match iter {
                        Iter::Range(lo, hi) => self.expr(lo).max(self.expr(hi)),
                        Iter::Each(e) => self.expr(e),
                    };
                    d.max(depth_of(pat)).max(self.block(body))
                }
                Stmt::Assign { value, .. } => self.expr(value),
                Stmt::Expr(e) => self.expr(e),
            };
            deep = deep.max(d);
        }
        if let Some(tail) = &b.tail {
            deep = deep.max(self.expr(tail));
        }
        deep.saturating_add(1)
    }

    fn all(&mut self, items: &[Expr]) -> u32 {
        items.iter().map(|e| self.expr(e)).fold(0, u32::max)
    }

    fn expr(&mut self, e: &Expr) -> u32 {
        self.nodes = self.nodes.saturating_add(1);
        let inner = match &e.kind {
            ExprKind::Int(_) | ExprKind::Str(_) | ExprKind::Bool(_) | ExprKind::Local(_) | ExprKind::Break | ExprKind::Continue => 0,
            ExprKind::Call(_, items) | ExprKind::Make(_, items) | ExprKind::Tuple(items) => self.all(items),
            // 调用一次，函数体就接在这里。
            ExprKind::Invoke(k, args) => {
                let callee = self.done.get(*k as usize).copied().unwrap_or_default();
                self.nodes = self.nodes.saturating_add(callee.nodes);
                self.all(args).max(callee.depth)
            }
            ExprKind::Field(inner, _) | ExprKind::Unary(_, inner) | ExprKind::Return(inner) => self.expr(inner),
            ExprKind::Binary(_, a, b) => self.expr(a).max(self.expr(b)),
            ExprKind::Block(b) => self.block(b),
            ExprKind::If(cond, then, other) => {
                let d = self.expr(cond).max(self.block(then));
                d.max(other.as_ref().map_or(0, |o| self.expr(o)))
            }
            ExprKind::Match(subject, arms) => {
                let mut d = self.expr(subject);
                for arm in arms {
                    d = d.max(depth_of(&arm.pat)).max(arm.guard.as_ref().map_or(0, |g| self.expr(g))).max(self.expr(&arm.body));
                }
                d
            }
        };
        inner.saturating_add(1)
    }
}

fn depth_of(p: &Pat) -> u32 {
    let inner = match p {
        Pat::Wild | Pat::Bind(_) | Pat::Int(_) | Pat::Str(_) | Pat::Bool(_) => 0,
        Pat::Variant(_, subs) | Pat::Tuple(subs) | Pat::Or(subs) => subs.iter().map(depth_of).fold(0, u32::max),
    };
    inner.saturating_add(1)
}
