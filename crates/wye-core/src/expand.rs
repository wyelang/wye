//! 把函数调用都展开以后，程序有多大、套了多少层。
//!
//! 不带契约的函数只是省得把同一段代码写好几遍。核对上界时，每个调用的地方都把函数体照着这一次的参数重新算一遍；
//! 解释器执行时也是一层套一层走进去。所以展开以后的程序，要守和不用函数的程序一样的上限：
//!
//! - 套的层数不超过程序包的嵌套上限（[`MAX_NEST`]）：核对和执行都是递归的，栈就是按这个层数留的；
//! - 表达式的个数不超过 [`MAX_EXPANDED`]：不设这一条，二十个函数、每个把前一个调用两次，核对的工作量就是一百万倍。
//!
//! 带契约的函数单独核对一次，调用它的地方不再走它的函数体：算个数时，一次这样的调用只是一个表达式。
//! 层数照旧要加（执行时还是要走进去）。它自己的函数体也要核对，所以另有一条：
//!
//! - 程序体、加上每个带契约的函数各自展开以后的个数，合起来不超过 [`MAX_EXPANDED`]。核对一个程序一共要走的就是这么多。
//!
//! 没有函数的程序用不着这几条：它的层数读包时已经卡过，一个包最多 1 MB、每个表达式至少占两个字节，个数也到不了上限。
//!
//! 调用自己的函数（S25）带着契约，核对时也只走一遍：它函数体里调用自己的那一处只是一个表达式，层数照函数体自己的算。
//! 执行时不一样：它同一时刻最多有 [`crate::ir::Function::levels`] 层在跑，一层套一层。所以层数另外记一个“执行时的”
//! （[`Size::deep`]）：调用自己的函数是函数体的层数乘上层数，别的和核对时的一样。它有自己的上限（[`MAX_DEEP`]），
//! 执行的一方照它留栈。没有这种函数的程序，两个数是一样的。
//!
//! 这是规矩，不是谁的结论：前端用它报错，几丁用同一份再核对一遍（和 `rules` 一样）。

use crate::ir::{Block, Expr, ExprKind, Iter, Pat, Program, Stmt};
use crate::pack::MAX_NEST;
use crate::rules::Problem;

/// 展开以后最多这么多个表达式。
pub const MAX_EXPANDED: u64 = 1 << 20;

/// 执行的时候最多套这么多层（调用自己的函数每多跑一层，它函数体的层数就再加一遍）。
/// 只有用了这种函数的探针才可能比 [`MAX_NEST`] 深；执行它的一方要照这个数留栈。
pub const MAX_DEEP: u32 = 8 * MAX_NEST;

/// 一段代码展开以后的大小。
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Size {
    /// 表达式的个数。
    pub nodes: u64,
    /// 最深套了几层（块、表达式、模式各算一层，和读包时数的一样）。调用自己的函数只算一遍：核对的时候就是走这么深。
    pub depth: u32,
    /// 执行的时候最深套几层：调用自己的函数照它最多同时跑几层乘进去。没有这种函数的程序，它和 `depth` 一样。
    pub deep: u32,
}

/// 核对整个程序。给出程序体展开以后的大小；不行的话，说是第几个函数超了（`None` 是程序体）。
///
/// 函数只能调用排在它前面的（类型那一层核对）；这里碰到不是这样的调用，就当它什么都没有调用。
pub fn check(p: &Program) -> Result<Size, (Option<usize>, Problem)> {
    let mut done: Vec<Callee> = Vec::with_capacity(p.funcs.len());
    // 单独核对的那些函数，各自要走多少个表达式，加起来。
    let mut apart = 0u64;
    for (k, f) in p.funcs.iter().enumerate() {
        let mut size = measure(&f.body, &done);
        // 调用自己的函数：它函数体里调用自己的那一处，上面当成了什么都没有调用。执行时最多同时跑这么多层。
        // 次数用完以后交出的那个值也要算、也要走：它是在调用的那一处算的，和函数体在同一个位置上。
        if let Some(recur) = &f.recur {
            let mut m = Measure { done: &done, nodes: 0 };
            let Deep(depth, deep) = m.expr(&recur.otherwise);
            size = Size { nodes: size.nodes.saturating_add(m.nodes), depth: size.depth.max(depth), deep: size.deep.max(deep) };
            size.deep = size.deep.saturating_mul(u32::try_from(f.levels().unwrap_or(1)).unwrap_or(u32::MAX));
        }
        // 从程序包里读出来的函数没有名字。
        fits(size, &if f.name.is_empty() { format!("第 {k} 个函数") } else { format!("函数 `{}` ", f.name) }).map_err(|e| (Some(k), e))?;
        let once = f.contract.is_some();
        if once {
            apart = apart.saturating_add(size.nodes);
        }
        done.push(Callee { size, once });
    }
    let size = measure(&p.body, &done);
    fits(size, "程序").map_err(|e| (None, e))?;
    if apart.saturating_add(size.nodes) > MAX_EXPANDED {
        return Err((None, Problem { msg: format!("程序体和各个带契约的函数加起来太大：核对时最多走 {MAX_EXPANDED} 个表达式"), hint: "带契约的函数各核对一次，它们里面调用的不带契约的函数照样要展开。少几个函数，或者给里面被调用很多次的那个函数也写上契约".into() }));
    }
    Ok(size)
}

/// 排在前面的一个函数：展开以后多大；是不是单独核对的（带契约）。
#[derive(Clone, Copy, Default)]
struct Callee {
    size: Size,
    once: bool,
}

fn fits(size: Size, what: &str) -> Result<(), Problem> {
    if size.depth > MAX_NEST {
        return Err(Problem { msg: format!("{what}把函数调用都展开以后套得太深：最多 {MAX_NEST} 层"), hint: "函数一层一层调用下去，层数是加起来的。少套几层花括号，或者少转几道手".into() });
    }
    if size.deep > MAX_DEEP {
        return Err(Problem {
            msg: format!("{what}执行起来套得太深：调用自己的函数每多跑一层，它里面套的层数就再加一遍，加起来最多 {MAX_DEEP} 层，这里是 {}", size.deep),
            hint: "把深度那个参数的上限写小一点；或者让调用自己的函数里面少套几层花括号——把不调用自己的那几段挪到另外的函数里".into(),
        });
    }
    if size.nodes > MAX_EXPANDED {
        return Err(Problem { msg: format!("{what}把函数调用都展开以后太大：最多 {MAX_EXPANDED} 个表达式"), hint: "每调用一次，函数体就算一遍。同一个函数不要在很多地方、一层套一层地调用".into() });
    }
    Ok(())
}

fn measure(body: &Block, done: &[Callee]) -> Size {
    let mut m = Measure { done, nodes: 0 };
    let Deep(depth, deep) = m.block(body);
    Size { nodes: m.nodes, depth, deep }
}

/// 套了几层：（核对的时候，执行的时候）。
#[derive(Clone, Copy, Default)]
struct Deep(u32, u32);

impl Deep {
    fn max(self, other: Deep) -> Deep {
        Deep(self.0.max(other.0), self.1.max(other.1))
    }

    /// 外面再套一层。
    fn wrapped(self) -> Deep {
        Deep(self.0.saturating_add(1), self.1.saturating_add(1))
    }
}

struct Measure<'a> {
    /// 排在前面的函数各有多大。
    done: &'a [Callee],
    nodes: u64,
}

impl Measure<'_> {
    fn block(&mut self, b: &Block) -> Deep {
        let mut deep = Deep::default();
        for s in &b.stmts {
            let d = match s {
                Stmt::Let { pat, init, else_ } => {
                    let d = depth_of(pat).max(self.expr(init));
                    d.max(else_.as_ref().map_or(Deep::default(), |b| self.block(b)))
                }
                Stmt::For { pat, iter, body, .. } => {
                    let d = match iter {
                        Iter::Range(lo, hi) => self.expr(lo).max(self.expr(hi)),
                        Iter::Each(e) => self.expr(e),
                    };
                    d.max(depth_of(pat)).max(self.block(body))
                }
                Stmt::Assign { value, .. } | Stmt::Push { value, .. } => self.expr(value),
                Stmt::Put { index, value, .. } => self.expr(index).max(self.expr(value)),
                Stmt::Expr(e) => self.expr(e),
            };
            deep = deep.max(d);
        }
        if let Some(tail) = &b.tail {
            deep = deep.max(self.expr(tail));
        }
        deep.wrapped()
    }

    fn all(&mut self, items: &[Expr]) -> Deep {
        items.iter().map(|e| self.expr(e)).fold(Deep::default(), Deep::max)
    }

    fn expr(&mut self, e: &Expr) -> Deep {
        self.nodes = self.nodes.saturating_add(1);
        let inner = match &e.kind {
            ExprKind::Int(_) | ExprKind::Str(_) | ExprKind::Bool(_) | ExprKind::Local(_) | ExprKind::Lend(_) | ExprKind::Break | ExprKind::Continue => Deep::default(),
            ExprKind::Call(_, items) | ExprKind::Make(_, items) | ExprKind::Tuple(items) | ExprKind::Array(items) => self.all(items),
            // 调用一次，函数体就接在这里。带契约的函数核对时不接（它单独核对过了），执行时还是要走进去：个数不加，层数照加。
            ExprKind::Invoke(k, args) => {
                let callee = self.done.get(*k as usize).copied().unwrap_or_default();
                if !callee.once {
                    self.nodes = self.nodes.saturating_add(callee.size.nodes);
                }
                self.all(args).max(Deep(callee.size.depth, callee.size.deep))
            }
            ExprKind::Field(inner, _) | ExprKind::Unary(_, inner) | ExprKind::Return(inner) | ExprKind::Index(_, inner) => self.expr(inner),
            ExprKind::Binary(_, a, b) => self.expr(a).max(self.expr(b)),
            ExprKind::Block(b) => self.block(b),
            ExprKind::If(cond, then, other) => {
                let d = self.expr(cond).max(self.block(then));
                d.max(other.as_ref().map_or(Deep::default(), |o| self.expr(o)))
            }
            ExprKind::Match(subject, arms) => {
                let mut d = self.expr(subject);
                for arm in arms {
                    d = d.max(depth_of(&arm.pat)).max(arm.guard.as_ref().map_or(Deep::default(), |g| self.expr(g))).max(self.expr(&arm.body));
                }
                d
            }
        };
        inner.wrapped()
    }
}

fn depth_of(p: &Pat) -> Deep {
    let inner = match p {
        Pat::Wild | Pat::Bind(_) | Pat::Int(_) | Pat::Str(_) | Pat::Bool(_) => Deep::default(),
        Pat::Variant(_, subs) | Pat::Tuple(subs) | Pat::Or(subs) => subs.iter().map(depth_of).fold(Deep::default(), Deep::max),
    };
    inner.wrapped()
}
