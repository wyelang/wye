//! 回执和修复的结论，在每条路上都恰好交代一次。
//!
//! 修复每做成一处改动，交出一份回执（`Change`）。回执的去处只有三个：`Outcome::done`（留下）、
//! `Outcome::reverted`（改回去）、`.with`（并进另一份回执）。结论（`Outcome`）里装着交给它的回执，
//! 它的去处只有一个：交出去，结束修复。
//!
//! 这里核对：顺着程序体的每一条路，每个这样的值都恰好走到一个去处。于是——
//! - 一条路上只交得出一个结论，做了的每处改动的回执都在它里面：要么都留下，要么都改回去；
//! - `Outcome::done` 手里一定有回执：说“改了”就真的改了；
//! - `Outcome::nothing`、`Outcome::failed` 不收回执：走到它们的路上，没有哪处改动做成过。
//!
//! 办法不带推导：每个要恰好用一次的变量占一位，顺着程序走，读一次清一位；
//! 几条路合到一处，剩下的要一样；离开的地方，不能有剩下的。
//!
//! 靠前面核对过的几件事（第一层，在调用这里之前）：类型都对；这样的值只出现在修复的程序体里，
//! 不在函数里、不在元组和一串值里、不在可变的变量里；模式里没有用 `_` 丢掉它们；
//! `let … else` 对不上的那一边不带着它们。会离开的代码，类型就是 `Never`。

use wye_core::ir::{BinOp, Block, Expr, ExprKind, Iter, LocalId, Pat, Program, Stmt};
use wye_core::rules::MAX_ONCE;
use wye_core::stdlib::Variant;
use wye_core::ty::Ty;

type R<T> = Result<T, String>;

struct Cx {
    /// 每个变量占哪一位；不用恰好用一次的是 0。
    bit: Vec<u64>,
    /// 手里拿着、还没有交代的。
    held: u64,
    /// 进每一层循环的时候手里拿着什么。
    loops: Vec<u64>,
}

/// 修复的程序体。`main` 是程序体自己的变量有几个（它们排在变量表的最前面）。
pub fn check(p: &Program, main: usize) -> R<()> {
    let mut bit = Vec::with_capacity(main);
    let mut next = 0;
    for local in p.locals.iter().take(main) {
        if !local.ty.once() {
            bit.push(0);
            continue;
        }
        if next == MAX_ONCE {
            return Err(format!("放回执和结论的变量超过了 {MAX_ONCE} 个"));
        }
        bit.push(1u64 << next);
        next += 1;
    }
    let mut cx = Cx { bit, held: 0, loops: Vec::new() };
    cx.block(&p.body)?;
    // 走到了最后：手里一份都不能剩。
    match cx.held {
        left if left != 0 && p.body.ty != Ty::Never => Err(format!("程序到头了，{} 里的回执还没有交代", cx.name(left))),
        _ => Ok(()),
    }
}

/// `let 模式 = 值 else { … }`：对不上的那些值里会不会带着回执。带着的话 `else` 里拿不到，就丢了。
///
/// 只放行看得出来的：对不上的只可能是别的变体，别的变体里没有要恰好用一次的东西。
pub fn complement_clean(pat: &Pat, ty: &Ty) -> bool {
    if !ty.once() {
        return true;
    }
    match pat {
        Pat::Wild | Pat::Bind(_) => true,
        Pat::Variant(v, subs) => {
            let Some(fields) = v.fields(ty) else { return false };
            let others_clean = Variant::of(ty).into_iter().filter(|o| o != v).all(|o| o.fields(ty).is_some_and(|fs| !fs.iter().any(Ty::once)));
            others_clean && fields.len() == subs.len() && subs.iter().zip(&fields).all(|(s, f)| complement_clean(s, f))
        }
        Pat::Int(_) | Pat::Str(_) | Pat::Bool(_) | Pat::Tuple(_) | Pat::Or(_) => false,
    }
}

impl Cx {
    fn bit(&self, id: LocalId) -> u64 {
        self.bit.get(id as usize).copied().unwrap_or(0)
    }

    /// 哪个变量占着这几位里最低的那一位。
    fn name(&self, bits: u64) -> String {
        let low = bits & bits.wrapping_neg();
        match self.bit.iter().position(|b| *b == low && low != 0) {
            Some(id) => format!("${id}"),
            None => "一份回执".into(),
        }
    }

    /// 模式取出来的变量：要恰好用一次的，从这里开始拿在手里。
    fn bind(&mut self, p: &Pat, own: &mut u64) {
        match p {
            Pat::Bind(id) => {
                self.held |= self.bit(*id);
                *own |= self.bit(*id);
            }
            Pat::Variant(_, subs) | Pat::Tuple(subs) | Pat::Or(subs) => subs.iter().for_each(|s| self.bind(s, own)),
            Pat::Wild | Pat::Int(_) | Pat::Str(_) | Pat::Bool(_) => {}
        }
    }

    /// 这几个变量到头了：不能还拿在手里。
    fn settled(&self, own: u64) -> R<()> {
        match self.held & own {
            0 => Ok(()),
            left => Err(format!("{} 里的回执还没有交代，它就到头了", self.name(left))),
        }
    }

    /// 不一定走到的一段（`&&`、`||` 的右边，一支的条件）不能交代回执。
    fn untouched(&self, before: u64) -> R<()> {
        if self.held == before {
            Ok(())
        } else {
            Err(format!("条件里交代了 {}", self.name(self.held ^ before)))
        }
    }

    /// 几条路合到一处（会离开的不算）：手里剩的要一样。
    fn join(&mut self, ends: &[Option<u64>]) -> R<()> {
        let mut rest = ends.iter().flatten();
        let Some(first) = rest.next() else { return Ok(()) };
        if let Some(other) = rest.find(|o| *o != first) {
            return Err(format!("几条路对 {} 的交代不一样", self.name(first ^ other)));
        }
        self.held = *first;
        Ok(())
    }

    /// 循环的一轮到头（走完，或者 break、continue）：手里的和进循环的时候一样。
    fn round(&self, entry: u64) -> R<()> {
        if self.held == entry {
            Ok(())
        } else {
            Err(format!("循环的一轮里，{} 的交代前后不一样", self.name(self.held ^ entry)))
        }
    }

    fn block(&mut self, b: &Block) -> R<()> {
        let mut own = 0;
        for s in &b.stmts {
            self.stmt(s, &mut own)?;
        }
        if let Some(tail) = &b.tail {
            self.expr(tail)?;
        }
        // 一定会离开的块：离开的地方核对过了。
        if b.ty == Ty::Never {
            return Ok(());
        }
        self.settled(own)
    }

    fn stmt(&mut self, s: &Stmt, own: &mut u64) -> R<()> {
        match s {
            Stmt::Let { pat, init, else_ } => {
                self.expr(init)?;
                // else 一定会离开：它里面怎么走，不影响后面手里拿着什么。
                if let Some(b) = else_ {
                    let held = self.held;
                    self.block(b)?;
                    self.held = held;
                }
                self.bind(pat, own);
                Ok(())
            }
            Stmt::For { pat, iter, body, .. } => {
                match iter {
                    Iter::Range(lo, hi) => {
                        self.expr(lo)?;
                        self.expr(hi)?;
                    }
                    Iter::Each(e) => self.expr(e)?,
                }
                let entry = self.held;
                self.loops.push(entry);
                let mut each = 0;
                self.bind(pat, &mut each);
                self.block(body)?;
                self.loops.pop();
                if body.ty != Ty::Never {
                    self.settled(each)?;
                    self.round(entry)?;
                }
                self.held = entry;
                Ok(())
            }
            Stmt::Assign { value, .. } | Stmt::Push { value, .. } => self.expr(value),
            Stmt::Put { index, value, .. } => {
                self.expr(index)?;
                self.expr(value)
            }
            Stmt::Expr(e) => self.expr(e),
        }
    }

    fn expr(&mut self, e: &Expr) -> R<()> {
        match &e.kind {
            ExprKind::Int(_) | ExprKind::Str(_) | ExprKind::Bool(_) | ExprKind::Lend(_) => Ok(()),
            // 读一次，就是交出去一次。
            ExprKind::Local(id) => {
                let bit = self.bit(*id);
                if bit != 0 && self.held & bit == 0 {
                    return Err(format!("${id} 里的回执已经交出去了，这里又用了一次"));
                }
                self.held &= !bit;
                Ok(())
            }
            ExprKind::Call(_, items) | ExprKind::Invoke(_, items) | ExprKind::Make(_, items) | ExprKind::Tuple(items) | ExprKind::Array(items) => items.iter().try_for_each(|i| self.expr(i)),
            ExprKind::Field(inner, _) | ExprKind::Unary(_, inner) | ExprKind::Index(_, inner) => self.expr(inner),
            ExprKind::Binary(op, a, b) => {
                self.expr(a)?;
                let before = self.held;
                self.expr(b)?;
                match op {
                    BinOp::And | BinOp::Or => self.untouched(before),
                    _ => Ok(()),
                }
            }
            ExprKind::Block(b) => self.block(b),
            ExprKind::If(cond, then, other) => {
                self.expr(cond)?;
                let before = self.held;
                self.block(then)?;
                let after_then = (then.ty != Ty::Never).then_some(self.held);
                self.held = before;
                let after_else = match other {
                    Some(other) => {
                        self.expr(other)?;
                        (other.ty != Ty::Never).then_some(self.held)
                    }
                    None => Some(before),
                };
                self.join(&[after_then, after_else])
            }
            ExprKind::Match(subject, arms) => {
                self.expr(subject)?;
                let before = self.held;
                let mut ends = Vec::with_capacity(arms.len());
                for arm in arms {
                    self.held = before;
                    let mut own = 0;
                    self.bind(&arm.pat, &mut own);
                    if let Some(guard) = &arm.guard {
                        let at_guard = self.held;
                        self.expr(guard)?;
                        self.untouched(at_guard)?;
                    }
                    self.expr(&arm.body)?;
                    if arm.body.ty != Ty::Never {
                        self.settled(own)?;
                        ends.push(Some(self.held));
                    }
                }
                self.join(&ends)
            }
            ExprKind::Return(inner) => {
                self.expr(inner)?;
                match self.held {
                    0 => Ok(()),
                    left => Err(format!("离开的时候，{} 里的回执还没有交代", self.name(left))),
                }
            }
            ExprKind::Break | ExprKind::Continue => match self.loops.last() {
                Some(entry) => self.round(*entry),
                None => Ok(()),
            },
        }
    }
}
