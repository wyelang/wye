//! 恰好用一次：回执和修复的结论，在每条路上都要交代一次，不多不少。
//!
//! 修复每做一处改动拿到一份回执（`Change`）。回执只有三个去处：交给 `Outcome::done`（改动留下）、
//! 交给 `Outcome::reverted`（改回去）、用 `.with` 并进另一份回执。结论（`Outcome`）里装着交给它的回执，
//! 它的去处只有一个：交出去，结束修复。这里核对的是：**顺着程序的每一条路走，每一份这样的值都恰好走到一个去处**。
//!
//! 核对完了，下面几件事就不用靠写程序的人自觉：
//! - 说“改了”的那条路上，真的有一处改动留下来（`Outcome::done` 要一份回执才写得出来）；
//! - 说“不用改”“没改成”的那条路上，手里没有回执——没有哪处改动是悄悄留下、或者悄悄改回去的；
//! - 做了的每一处改动，结论里都有交代：要么都留下，要么都改回去。
//!
//! 输入是核心表示（修复的程序体）。几丁在节点上照同样的办法再核对一遍（`chitin` 的 `once.rs`），
//! 所以这里不做推导：每个要恰好用一次的变量占一位，顺着程序走，读一次就清掉这一位；
//! 分岔的地方，几条路走完以后手里剩的要一样；离开的地方，手里不能有剩的。
//!
//! 模式那一半（不能用 `_` 丢掉、`let … else` 对不上的那一边不能带着回执）在类型检查里查，那里有模式在源文件里的位置。

use wye_core::ir::{BinOp, Block, Expr, ExprKind, Iter, Local, LocalId, Pat, Stmt};
use wye_core::rules::MAX_ONCE;
use wye_core::stdlib::Variant;
use wye_core::ty::Ty;
use wye_syntax::{Diag, Span};

type R<T> = Result<T, Diag>;

/// 回执怎么交代。
const HOW: &str = "一份回执是一处已经做了的改动，要交代它怎么办。留下：Outcome::done(回执, \"说明\")；改回去：Outcome::reverted(回执, \"说明\")；手里有两份，先用 a.with(b) 并成一份。Outcome::nothing 和 Outcome::failed 说的是“什么都没改”，手里还有回执的时候不能用";

/// 里面可能有回执的值（`Option<Change>` 这类）怎么交代。
const OPEN: &str = "这个值里可能有一份回执。用 match 把它拆开，有回执的那一支要交代：Some(change) => Outcome::done(change, \"说明\")，没有的那一支才能写 Outcome::nothing 或 Outcome::failed";

/// 结论怎么交代。
const CONCLUDE: &str = "结论算出来就要交出去：写在最后一行（不带分号），或者 return 它。一项修复只交出一个结论";

struct Cx<'a> {
    locals: &'a [Local],
    /// 每个变量是在源文件的哪里声明的。
    decls: &'a [Span],
    /// 每个变量占第几位。不用恰好用一次的没有。
    bit: Vec<Option<u8>>,
    /// 现在手里拿着、还没有交代的。
    held: u64,
    /// 进每一层循环的时候手里拿着什么。
    loops: Vec<u64>,
}

fn span(at: wye_core::ir::At) -> Span {
    Span { start: at.start, end: at.end }
}

/// 一个表达式的“值”写在哪里：块的话是它最后那个表达式。
fn value_at(e: &Expr) -> Span {
    match &e.kind {
        ExprKind::Block(Block { tail: Some(tail), .. }) => value_at(tail),
        _ => span(e.at),
    }
}

/// 这种值里有没有回执。没有的话，要恰好用一次的就只是结论。
pub fn holds_receipt(t: &Ty) -> bool {
    match t {
        Ty::Change => true,
        Ty::Option(t) | Ty::Seq(t) | Ty::Array(t, _) => holds_receipt(t),
        Ty::Result(t, e) => holds_receipt(t) || holds_receipt(e),
        Ty::Tuple(items) => items.iter().any(holds_receipt),
        _ => false,
    }
}

/// 修复的程序体里，每个要恰好用一次的值是不是在每条路上都恰好交代了一次。
/// `locals` 是程序体自己的变量，`decls` 是它们各自声明的位置。
pub fn check(body: &Block, locals: &[Local], decls: &[Span]) -> R<()> {
    let mut bit = Vec::with_capacity(locals.len());
    let mut used = 0;
    for (local, decl) in locals.iter().zip(decls) {
        if !local.ty.once() {
            bit.push(None);
            continue;
        }
        if used == MAX_ONCE {
            return Err(Diag::new(*decl, format!("一项修复里，放回执和结论的变量最多 {MAX_ONCE} 个")).hint("一项修复只修一件事。拿到回执就在那一支里交代，不用一个个都起名字留着"));
        }
        bit.push(Some(used as u8));
        used += 1;
    }
    let mut cx = Cx { locals, decls, bit, held: 0, loops: Vec::new() };
    cx.block(body)?;
    // 走到了最后：手里一份都不能剩。各层花括号到头的时候已经查过，这里是再看一眼。
    if cx.held != 0 && body.ty != Ty::Never {
        let id = cx.owner(cx.held);
        let (what, how) = cx.what(id);
        return Err(Diag::new(decls.get(id as usize).copied().unwrap_or(Span { start: 0, end: 0 }), format!("{what}还没有交代，修复就结束了")).hint(how));
    }
    Ok(())
}

/// `let 模式 = 值 else { … }` 里，模式对不上的那些值会不会带着回执。带着的话，`else` 里拿不到它，这份回执就丢了。
///
/// 只看得出来的才放行：对不上的只可能是别的变体，而别的变体里没有要恰好用一次的东西。
pub fn complement_clean(pat: &Pat, ty: &Ty) -> bool {
    if !ty.once() {
        return true;
    }
    match pat {
        // 什么值都对得上：没有“对不上的那些”。
        Pat::Wild | Pat::Bind(_) => true,
        Pat::Variant(v, subs) => {
            let others = Variant::of(ty).into_iter().filter(|other| other != v).all(|other| other.fields(ty).is_some_and(|fields| fields.iter().all(|f| !f.once())));
            others && v.fields(ty).is_some_and(|fields| fields.len() == subs.len() && subs.iter().zip(&fields).all(|(sub, field)| complement_clean(sub, field)))
        }
        Pat::Int(_) | Pat::Str(_) | Pat::Bool(_) | Pat::Tuple(_) | Pat::Or(_) => false,
    }
}

impl Cx<'_> {
    fn bit(&self, id: LocalId) -> Option<u64> {
        self.bit.get(id as usize).copied().flatten().map(|n| 1u64 << n)
    }

    /// 占着这一位的是哪个变量。
    fn owner(&self, bits: u64) -> LocalId {
        let n = bits.trailing_zeros() as u8;
        self.bit.iter().position(|b| *b == Some(n)).unwrap_or(0) as LocalId
    }

    /// 报错里怎么称呼这个变量，和该怎么交代它。
    fn what(&self, id: LocalId) -> (String, &'static str) {
        match self.locals.get(id as usize) {
            Some(l) if l.ty == Ty::Change => (format!("回执 `{}` ", l.name), HOW),
            Some(l) if l.ty == Ty::Outcome => (format!("结论 `{}` ", l.name), CONCLUDE),
            Some(l) if holds_receipt(&l.ty) => (format!("`{}`（{}，里面可能有回执）", l.name, l.ty), OPEN),
            Some(l) => (format!("`{}`（{}，里面可能有结论）", l.name, l.ty), CONCLUDE),
            None => ("一份回执".to_string(), HOW),
        }
    }

    /// 这几个变量出了它们的花括号：手里不能还拿着。`at` 是到头的地方；没有就指在变量声明的地方。
    fn settled(&self, own: &[LocalId], at: Option<Span>) -> R<()> {
        for id in own {
            if self.bit(*id).is_some_and(|bit| self.held & bit != 0) {
                let (what, how) = self.what(*id);
                let decl = self.decls.get(*id as usize).copied().unwrap_or(Span { start: 0, end: 0 });
                return Err(Diag::new(at.unwrap_or(decl), format!("{what}还没有交代，这条路就到头了")).hint(how));
            }
        }
        Ok(())
    }

    /// 条件里（`&&`、`||` 的右边，`match` 一支的 `if`）不能交代回执：这一段不一定走到。
    fn untouched(&self, before: u64, at: Span) -> R<()> {
        if self.held == before {
            return Ok(());
        }
        let (what, _) = self.what(self.owner(self.held ^ before));
        Err(Diag::new(at, format!("条件里不能交代{}", what.trim_end())).hint("条件这一段不一定走得到（&&、|| 的右边，match 一支的 if）。把交代回执的那一步挪到分支里面去"))
    }

    /// 几条路走到同一个地方：手里剩的要一样。会离开的那几条不算。
    fn join(&mut self, ends: &[Option<u64>], at: Span) -> R<()> {
        let mut all = ends.iter().flatten();
        let Some(first) = all.next() else { return Ok(()) };
        if let Some(other) = all.find(|other| *other != first) {
            let (what, _) = self.what(self.owner(first ^ other));
            return Err(Diag::new(at, format!("{what}在这几条路上的交代不一样：有的路上交出去了，有的路上还在手里")).hint("要么每条路都交代它，要么都不动它、留到后面一起交代。哪条路上该结束，就在那里 return 带着它的结论"));
        }
        self.held = *first;
        Ok(())
    }

    /// 循环的一轮走完（或者用 break、continue 离开这一轮）：手里的要和进循环的时候一样。
    fn round(&self, entry: u64, at: Span) -> R<()> {
        if self.held == entry {
            return Ok(());
        }
        let id = self.owner(self.held ^ entry);
        let (what, how) = self.what(id);
        if self.bit(id).is_some_and(|bit| entry & bit != 0) {
            Err(Diag::new(at, format!("循环里把外面的{what}交出去了")).hint("循环体可能一轮都不走，也可能走好几轮，回执却要恰好交代一次。把这一步挪到循环外面；或者在循环里直接 return 一个带着它的结论"))
        } else {
            Err(Diag::new(at, format!("{what}还没有交代，这一轮就到头了")).hint(how))
        }
    }

    /// 模式取出来的变量里，要恰好用一次的从这里开始拿在手里。
    fn bind(&mut self, p: &Pat, own: &mut Vec<LocalId>) {
        match p {
            Pat::Bind(id) => {
                if let Some(bit) = self.bit(*id) {
                    self.held |= bit;
                    own.push(*id);
                }
            }
            Pat::Variant(_, subs) | Pat::Tuple(subs) | Pat::Or(subs) => subs.iter().for_each(|s| self.bind(s, own)),
            Pat::Wild | Pat::Int(_) | Pat::Str(_) | Pat::Bool(_) => {}
        }
    }

    fn block(&mut self, b: &Block) -> R<()> {
        let mut own = Vec::new();
        for s in &b.stmts {
            self.stmt(s, &mut own)?;
        }
        if let Some(tail) = &b.tail {
            self.expr(tail)?;
        }
        // 一定会离开的块：离开的地方已经查过了。
        if b.ty == Ty::Never {
            return Ok(());
        }
        self.settled(&own, b.tail.as_ref().map(|t| value_at(t)))
    }

    fn stmt(&mut self, s: &Stmt, own: &mut Vec<LocalId>) -> R<()> {
        match s {
            Stmt::Let { pat, init, else_ } => {
                self.expr(init)?;
                // else 里一定会离开；走没走它，后面手里拿着的都是对上了以后的样子。
                if let Some(b) = else_ {
                    let held = self.held;
                    self.block(b)?;
                    self.held = held;
                }
                self.bind(pat, own);
                Ok(())
            }
            Stmt::For { pat, iter, body, at } => {
                match iter {
                    Iter::Range(lo, hi) => {
                        self.expr(lo)?;
                        self.expr(hi)?;
                    }
                    Iter::Each(e) => self.expr(e)?,
                }
                let entry = self.held;
                self.loops.push(entry);
                // 一串值的成员不会是回执；照样走一遍，不靠这一条。
                let mut each = Vec::new();
                self.bind(pat, &mut each);
                self.block(body)?;
                self.loops.pop();
                if body.ty != Ty::Never {
                    self.settled(&each, None)?;
                    self.round(entry, span(*at))?;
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
            // 读一次就是交出去一次。
            ExprKind::Local(id) => {
                let Some(bit) = self.bit(*id) else { return Ok(()) };
                if self.held & bit == 0 {
                    let (what, _) = self.what(*id);
                    return Err(Diag::new(span(e.at), format!("{what}前面已经交出去了")).hint("要恰好用一次的值只能交出去一次。两处都要用它，说明这两处不该在同一条路上：分到 if 或 match 的两个分支里写"));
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
                    BinOp::And | BinOp::Or => self.untouched(before, span(b.at)),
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
                self.join(&[after_then, after_else], span(e.at))
            }
            ExprKind::Match(subject, arms) => {
                self.expr(subject)?;
                let before = self.held;
                let mut ends = Vec::new();
                for arm in arms {
                    self.held = before;
                    let mut own = Vec::new();
                    self.bind(&arm.pat, &mut own);
                    if let Some(guard) = &arm.guard {
                        let at_guard = self.held;
                        self.expr(guard)?;
                        self.untouched(at_guard, span(guard.at))?;
                    }
                    self.expr(&arm.body)?;
                    if arm.body.ty != Ty::Never {
                        self.settled(&own, Some(value_at(&arm.body)))?;
                        ends.push(Some(self.held));
                    }
                }
                self.join(&ends, span(e.at))
            }
            ExprKind::Return(inner) => {
                self.expr(inner)?;
                if self.held == 0 {
                    return Ok(());
                }
                let (what, how) = self.what(self.owner(self.held));
                Err(Diag::new(span(e.at), format!("从这里离开的时候，{what}还没有交代")).hint(how))
            }
            ExprKind::Break | ExprKind::Continue => match self.loops.last() {
                Some(entry) => self.round(*entry, span(e.at)),
                None => Ok(()),
            },
        }
    }
}
