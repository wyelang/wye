//! 把程序里的每个表达式走一遍。
//!
//! 顺序是“先里后外、先左后右”：一个调用的参数先于这个调用本身，前一句先于后一句——也就是程序执行时的先后。
//! 后面几层“看一看程序里调用了什么”都用它，免得每一层自己写一遍递归、漏掉某个角落。

use std::collections::HashMap;

use crate::ir::{Block, Expr, ExprKind, Iter, Program, Stmt};
use crate::ty::Ty;

/// 对程序里的每个表达式调用一次 `f`：先是各个函数里的，再是程序体里的。
pub fn exprs<'a>(program: &'a Program, f: &mut dyn FnMut(&'a Expr)) {
    program.funcs.iter().for_each(|func| block(&func.body, f, &mut |_| {}));
    block(&program.body, f, &mut |_| {});
}

/// 对程序里每个表达式、每个块的类型调用一次 `f`（变量的类型、函数的返回类型不在里面）。
pub fn types<'a>(program: &'a Program, f: &mut dyn FnMut(&'a Ty)) {
    let mut seen: Vec<&'a Ty> = Vec::new();
    {
        let mut of_block = |b: &'a Block| seen.push(&b.ty);
        program.funcs.iter().for_each(|func| block(&func.body, &mut |_| {}, &mut of_block));
        block(&program.body, &mut |_| {}, &mut of_block);
    }
    exprs(program, &mut |e| seen.push(&e.ty));
    seen.into_iter().for_each(f);
}

/// 每个表达式在 [`exprs`] 里排第几个（从 0 数起）。理由（[`Program::proofs`]）就是按这个编号指到表达式上的。
///
/// 表达式是按它在内存里的位置认的：这张表只在 `program` 不动的时候有用。
pub fn numbering(program: &Program) -> HashMap<*const Expr, u32> {
    let mut out = HashMap::new();
    exprs(program, &mut |e| {
        let n = out.len() as u32;
        out.insert(std::ptr::from_ref(e), n);
    });
    out
}

/// 只走这一段代码（调用到的函数不跟进去）。
pub fn exprs_in<'a>(body: &'a Block, f: &mut dyn FnMut(&'a Expr)) {
    block(body, f, &mut |_| {});
}

/// `g` 是每个块都要过一遍的。
fn block<'a>(b: &'a Block, f: &mut dyn FnMut(&'a Expr), g: &mut dyn FnMut(&'a Block)) {
    g(b);
    for s in &b.stmts {
        match s {
            Stmt::Let { init, else_, .. } => {
                expr(init, f, g);
                if let Some(b) = else_ {
                    block(b, f, g);
                }
            }
            Stmt::For { iter, body, .. } => {
                match iter {
                    Iter::Range(lo, hi) => {
                        expr(lo, f, g);
                        expr(hi, f, g);
                    }
                    Iter::Each(e) => expr(e, f, g),
                }
                block(body, f, g);
            }
            Stmt::Assign { value, .. } => expr(value, f, g),
            Stmt::Expr(e) => expr(e, f, g),
        }
    }
    if let Some(tail) = &b.tail {
        expr(tail, f, g);
    }
}

fn expr<'a>(e: &'a Expr, f: &mut dyn FnMut(&'a Expr), g: &mut dyn FnMut(&'a Block)) {
    match &e.kind {
        ExprKind::Call(_, items) | ExprKind::Invoke(_, items) | ExprKind::Make(_, items) | ExprKind::Tuple(items) | ExprKind::Array(items) => items.iter().for_each(|i| expr(i, f, g)),
        ExprKind::Field(inner, _) | ExprKind::Unary(_, inner) | ExprKind::Return(inner) | ExprKind::Index(_, inner) => expr(inner, f, g),
        ExprKind::Binary(_, a, b) => {
            expr(a, f, g);
            expr(b, f, g);
        }
        ExprKind::Block(b) => block(b, f, g),
        ExprKind::If(cond, then, other) => {
            expr(cond, f, g);
            block(then, f, g);
            if let Some(other) = other {
                expr(other, f, g);
            }
        }
        ExprKind::Match(subject, arms) => {
            expr(subject, f, g);
            for arm in arms {
                if let Some(guard) = &arm.guard {
                    expr(guard, f, g);
                }
                expr(&arm.body, f, g);
            }
        }
        ExprKind::Int(_) | ExprKind::Str(_) | ExprKind::Bool(_) | ExprKind::Local(_) | ExprKind::Break | ExprKind::Continue => {}
    }
    f(e);
}
