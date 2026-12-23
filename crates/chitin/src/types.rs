//! 第一层：每个表达式上写的类型都对，每个变量用在它活着的地方。
//!
//! 核心表示里类型全部写明了，所以这里不推导：由各个部分的类型算出整个表达式该是什么类型，和写着的比，不一样就拒。

use wye_core::cost::{MAX_INPUT, MAX_PARAMS};
use wye_core::ir::{BinOp, Block, Expr, ExprKind, Iter, LocalId, Pat, Program, Stmt, UnOp};
use wye_core::stdlib;
use wye_core::ty::{Ty, MAX_TUPLE};

use crate::cover::{self, covers};

type R<T> = Result<T, String>;

/// 一个变量现在能不能用。
#[derive(Clone, Copy, PartialEq)]
enum Life {
    /// 还没有声明。
    Unborn,
    Live,
    /// 出了声明它的花括号。
    Gone,
}

struct Cx<'a> {
    program: &'a Program,
    life: Vec<Life>,
    /// 现在活着的变量，按声明的先后。
    live: Vec<LocalId>,
    /// 现在在几层循环里面。
    loops: u32,
    fuel: u64,
}

pub fn check(p: &Program) -> R<()> {
    let mut cx = Cx { program: p, life: vec![Life::Unborn; p.locals.len()], live: Vec::new(), loops: 0, fuel: cover::FUEL };
    for (i, l) in p.locals.iter().enumerate() {
        well_formed(&l.ty).map_err(|e| format!("变量 ${i}：{e}"))?;
    }
    // 要么是检查：没有参数，给出结论；要么是探针：有参数，给出数据。没有第三种。
    match (p.params.len(), &p.ret) {
        (0, Ty::Finding) => {}
        (1..=MAX_PARAMS, t) if t.is_data() => well_formed(t).map_err(|e| format!("返回类型：{e}"))?,
        (n, t) => return Err(format!("{n} 个参数、给出 {t} 的程序，既不是检查也不是探针")),
    }
    for (i, max) in p.params.iter().enumerate() {
        if *max == 0 || *max > MAX_INPUT {
            return Err(format!("参数 ${i} 的上限不对"));
        }
        cx.declare(i as LocalId, &Ty::Str, false)?;
    }
    cx.block(&p.body)?;
    if p.body.ty != Ty::Never {
        want(&p.body.ty, &p.ret, "程序最后")?;
    }
    // 表里每个变量都恰好被声明了一次。
    match cx.life.iter().position(|l| *l == Life::Unborn) {
        Some(i) => Err(format!("变量 ${i} 在表里，程序里却没有声明它")),
        None => Ok(()),
    }
}

/// 一个值的类型：不太大，元组是 2 到 8 个成员，里面没有 `Never`。
fn well_formed(t: &Ty) -> R<()> {
    fn parts(t: &Ty) -> R<()> {
        match t {
            Ty::Never => Err("值的类型里不能有 Never".into()),
            Ty::Tuple(items) if !(2..=MAX_TUPLE).contains(&items.len()) => Err(format!("元组有 {} 个成员", items.len())),
            Ty::Tuple(items) => items.iter().try_for_each(parts),
            Ty::Option(t) | Ty::Seq(t) => parts(t),
            Ty::Result(t, e) => parts(t).and_then(|()| parts(e)),
            Ty::Int | Ty::Bool | Ty::Str | Ty::Unit | Ty::Finding | Ty::FsError | Ty::Listener | Ty::Proc => Ok(()),
        }
    }
    if t.fits() {
        parts(t)
    } else {
        Err("类型太大了".into())
    }
}

fn want(got: &Ty, want: &Ty, what: &str) -> R<()> {
    if got == want {
        Ok(())
    } else {
        Err(format!("{what}要的是 {want}，这里是 {got}"))
    }
}

/// 几条路合成一个类型：会离开的那几条不算。
fn merge<'t>(tys: impl Iterator<Item = &'t Ty>) -> R<Ty> {
    let mut out = Ty::Never;
    for t in tys.filter(|t| **t != Ty::Never) {
        if out == Ty::Never {
            out = t.clone();
        } else {
            want(t, &out, "分支")?;
        }
    }
    Ok(out)
}

impl Cx<'_> {
    fn leave(&mut self, mark: usize) {
        for id in self.live.split_off(mark) {
            self.life[id as usize] = Life::Gone;
        }
    }

    /// 声明一个变量。`plain` 表示它是 `let` 后面单独的一个名字：只有这样的变量可以是可变的。
    fn declare(&mut self, id: LocalId, ty: &Ty, plain: bool) -> R<()> {
        let Some(l) = self.program.locals.get(id as usize) else { return Err(format!("没有变量 ${id}")) };
        if self.life[id as usize] != Life::Unborn {
            return Err(format!("变量 ${id} 声明了两次"));
        }
        want(&l.ty, ty, &format!("变量 ${id} "))?;
        if l.mutable && !plain {
            return Err(format!("变量 ${id} 不能是可变的"));
        }
        self.life[id as usize] = Life::Live;
        self.live.push(id);
        Ok(())
    }

    fn local(&self, id: LocalId) -> R<&wye_core::ir::Local> {
        match (self.program.locals.get(id as usize), self.life.get(id as usize)) {
            (Some(l), Some(Life::Live)) => Ok(l),
            _ => Err(format!("这里用不了变量 ${id}")),
        }
    }

    fn block(&mut self, b: &Block) -> R<()> {
        let mark = self.live.len();
        let mut left = false;
        for s in &b.stmts {
            if left {
                return Err("离开之后还有语句".into());
            }
            self.stmt(s)?;
            left = matches!(s, Stmt::Expr(e) if e.ty == Ty::Never);
        }
        let ty = match &b.tail {
            Some(_) if left => return Err("离开之后还有一个值".into()),
            Some(e) => {
                self.expr(e)?;
                e.ty.clone()
            }
            None if left => Ty::Never,
            None => Ty::Unit,
        };
        self.leave(mark);
        want(&b.ty, &ty, "块上写的类型不对：")
    }

    fn stmt(&mut self, s: &Stmt) -> R<()> {
        match s {
            Stmt::Let { pat, init, else_ } => {
                self.value(init)?;
                // else 里看不到这个 let 声明的变量：先查 else，再声明。
                if let Some(b) = else_ {
                    self.block(b)?;
                    want(&b.ty, &Ty::Never, "let 的 else ")?;
                }
                self.pat(pat, &init.ty, true, false)?;
                match else_ {
                    None => self.covered(&[pat], &init.ty),
                    Some(_) => Ok(()),
                }
            }
            Stmt::For { pat, iter, body, .. } => {
                let item = match iter {
                    Iter::Range(lo, hi) => {
                        self.typed(lo, &Ty::Int, "范围")?;
                        self.typed(hi, &Ty::Int, "范围")?;
                        Ty::Int
                    }
                    Iter::Each(e) => {
                        self.value(e)?;
                        match &e.ty {
                            Ty::Seq(item) => (**item).clone(),
                            other => return Err(format!("for 遍历的是 {other}")),
                        }
                    }
                };
                let mark = self.live.len();
                self.pat(pat, &item, false, false)?;
                self.covered(&[pat], &item)?;
                self.loops += 1;
                self.block(body)?;
                self.loops -= 1;
                self.leave(mark);
                nothing(&body.ty)
            }
            Stmt::Assign { local, value } => {
                self.value(value)?;
                let l = self.local(*local)?;
                if !l.mutable {
                    return Err(format!("变量 ${local} 不能再赋值"));
                }
                want(&value.ty, &l.ty, "赋值")
            }
            Stmt::Expr(e) => {
                self.expr(e)?;
                nothing(&e.ty)
            }
        }
    }

    /// 一个要拿来用的值：不能是只会离开的东西。
    fn value(&mut self, e: &Expr) -> R<()> {
        self.expr(e)?;
        if e.ty == Ty::Never {
            return Err("这里要一个值，却是一段只会离开的代码".into());
        }
        Ok(())
    }

    fn typed(&mut self, e: &Expr, ty: &Ty, what: &str) -> R<()> {
        self.value(e)?;
        want(&e.ty, ty, what)
    }

    fn expr(&mut self, e: &Expr) -> R<()> {
        let ty = self.kind(e)?;
        want(&e.ty, &ty, "表达式上写的类型不对：")?;
        if ty == Ty::Never {
            Ok(())
        } else {
            well_formed(&ty)
        }
    }

    /// 由各个部分的类型，算出这个表达式该是什么类型。
    fn kind(&mut self, e: &Expr) -> R<Ty> {
        Ok(match &e.kind {
            ExprKind::Int(_) => Ty::Int,
            ExprKind::Str(_) => Ty::Str,
            ExprKind::Bool(_) => Ty::Bool,
            ExprKind::Local(id) => self.local(*id)?.ty.clone(),
            ExprKind::Call(f, args) => {
                args.iter().try_for_each(|a| self.value(a))?;
                let (recv, args) = match f.method() {
                    None => (None, args.as_slice()),
                    Some((owner, _)) => match args.split_first() {
                        Some((recv, rest)) if recv.ty.head() == owner => (Some(&recv.ty), rest),
                        _ => return Err(format!("{} 的接收者不对", f.name())),
                    },
                };
                let params = f.params();
                if params.len() != args.len() {
                    return Err(format!("{} 的参数个数不对", f.name()));
                }
                for (p, a) in params.iter().zip(args) {
                    want(&a.ty, &p.ty, f.name())?;
                }
                f.ret(recv)
            }
            ExprKind::Make(v, args) => {
                args.iter().try_for_each(|a| self.value(a))?;
                // `None`、`Ok(…)` 的完整类型看不出来，以写着的为准；写着的要真有这个变体，成员也要对得上。
                let Some(fields) = v.fields(&e.ty) else { return Err(format!("{} 没有变体 {}", e.ty, v.name())) };
                if fields.len() != args.len() {
                    return Err(format!("{} 的成员个数不对", v.name()));
                }
                for (f, a) in fields.iter().zip(args) {
                    want(&a.ty, f, v.name())?;
                }
                e.ty.clone()
            }
            ExprKind::Field(inner, f) => {
                self.value(inner)?;
                let name = f.name().split_once('.').map_or("", |(_, n)| n);
                if stdlib::field(&inner.ty, name) != Some(*f) {
                    return Err(format!("{} 没有字段 {}", inner.ty, f.name()));
                }
                f.ty()
            }
            ExprKind::Unary(op, inner) => {
                let ty = match op {
                    UnOp::Not => Ty::Bool,
                    UnOp::Neg => Ty::Int,
                };
                self.typed(inner, &ty, "一元运算")?;
                ty
            }
            ExprKind::Binary(op, a, b) => {
                self.value(a)?;
                self.value(b)?;
                want(&b.ty, &a.ty, op.symbol())?;
                let (operand, out) = match op {
                    BinOp::Or | BinOp::And => (Ty::Bool, Ty::Bool),
                    BinOp::Eq | BinOp::Ne if matches!(a.ty, Ty::Int | Ty::Str | Ty::Bool) => (a.ty.clone(), Ty::Bool),
                    BinOp::Eq | BinOp::Ne => return Err(format!("{} 不能拿来比 {}", op.symbol(), a.ty)),
                    BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => (Ty::Int, Ty::Bool),
                    BinOp::BitOr | BinOp::BitAnd | BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => (Ty::Int, Ty::Int),
                };
                want(&a.ty, &operand, op.symbol())?;
                out
            }
            ExprKind::Tuple(items) => {
                items.iter().try_for_each(|i| self.value(i))?;
                if items.is_empty() {
                    Ty::Unit
                } else {
                    Ty::Tuple(items.iter().map(|i| i.ty.clone()).collect())
                }
            }
            ExprKind::Block(b) => {
                self.block(b)?;
                b.ty.clone()
            }
            ExprKind::If(cond, then, other) => {
                self.typed(cond, &Ty::Bool, "if 的条件")?;
                self.block(then)?;
                match other {
                    None => {
                        nothing(&then.ty)?;
                        Ty::Unit
                    }
                    Some(other) => {
                        self.expr(other)?;
                        merge([&then.ty, &other.ty].into_iter())?
                    }
                }
            }
            ExprKind::Match(subject, arms) => {
                self.value(subject)?;
                for arm in arms {
                    let mark = self.live.len();
                    self.pat(&arm.pat, &subject.ty, false, false)?;
                    if let Some(g) = &arm.guard {
                        self.typed(g, &Ty::Bool, "这一支的条件")?;
                    }
                    self.expr(&arm.body)?;
                    self.leave(mark);
                }
                // 带条件的那几支不算数：条件可能不成立。
                let sure: Vec<&Pat> = arms.iter().filter(|a| a.guard.is_none()).map(|a| &a.pat).collect();
                self.covered(&sure, &subject.ty)?;
                merge(arms.iter().map(|a| &a.body.ty))?
            }
            ExprKind::Return(inner) => {
                self.typed(inner, &self.program.ret, "return ")?;
                Ty::Never
            }
            ExprKind::Break | ExprKind::Continue if self.loops > 0 => Ty::Never,
            ExprKind::Break | ExprKind::Continue => return Err("break、continue 不在循环里".into()),
        })
    }

    fn covered(&mut self, rows: &[&Pat], ty: &Ty) -> R<()> {
        match covers(rows, ty, &mut self.fuel) {
            Ok(true) => Ok(()),
            Ok(false) => Err(format!("模式没有盖住 {ty} 的每一种情况")),
            Err(cover::TooHard) => Err("模式太复杂，查不完".into()),
        }
    }

    /// `plain` 只在 `let` 的最外层是真；`in_or` 表示在“多选一”里面，那里不能取变量。
    fn pat(&mut self, p: &Pat, ty: &Ty, plain: bool, in_or: bool) -> R<()> {
        let mismatch = || Err(format!("模式对不上 {ty}"));
        match p {
            Pat::Wild => Ok(()),
            Pat::Bind(_) if in_or => Err("“多选一”的模式里不能取变量".into()),
            Pat::Bind(id) => self.declare(*id, ty, plain),
            Pat::Int(_) => want(ty, &Ty::Int, "数字模式"),
            Pat::Str(_) => want(ty, &Ty::Str, "文字模式"),
            Pat::Bool(_) => want(ty, &Ty::Bool, "布尔模式"),
            Pat::Variant(v, subs) => match v.fields(ty) {
                Some(fields) if fields.len() == subs.len() => subs.iter().zip(&fields).try_for_each(|(s, f)| self.pat(s, f, false, in_or)),
                _ => mismatch(),
            },
            Pat::Tuple(subs) => match ty {
                Ty::Unit if subs.is_empty() => Ok(()),
                Ty::Tuple(fields) if fields.len() == subs.len() => subs.iter().zip(fields).try_for_each(|(s, f)| self.pat(s, f, false, in_or)),
                _ => mismatch(),
            },
            Pat::Or(subs) => subs.iter().try_for_each(|s| self.pat(s, ty, false, true)),
        }
    }
}

/// 算出来的值不能悄悄丢掉：这里只能没有值。
fn nothing(ty: &Ty) -> R<()> {
    match ty {
        Ty::Unit | Ty::Never => Ok(()),
        other => Err(format!("算出了一个 {other}，却没有用它")),
    }
}
