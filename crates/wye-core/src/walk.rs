//! 把程序里的每个表达式走一遍。
//!
//! 顺序是“先里后外、先左后右”：一个调用的参数先于这个调用本身，前一句先于后一句——也就是程序执行时的先后。
//! 后面几层“看一看程序里调用了什么”都用它，免得每一层自己写一遍递归、漏掉某个角落。

use std::collections::HashMap;

use crate::ir::{Block, Expr, ExprKind, Iter, Program, Stmt};

/// 对程序里的每个表达式调用一次 `f`：先是各个函数里的，再是程序体里的。
pub fn exprs<'a>(program: &'a Program, f: &mut dyn FnMut(&'a Expr)) {
    program.funcs.iter().for_each(|func| block(&func.body, f));
    block(&program.body, f);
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
    block(body, f);
}

fn block<'a>(b: &'a Block, f: &mut dyn FnMut(&'a Expr)) {
    for s in &b.stmts {
        match s {
            Stmt::Let { init, else_, .. } => {
                expr(init, f);
                if let Some(b) = else_ {
                    block(b, f);
                }
            }
            Stmt::For { iter, body, .. } => {
                match iter {
                    Iter::Range(lo, hi) => {
                        expr(lo, f);
                        expr(hi, f);
                    }
                    Iter::Each(e) => expr(e, f),
                }
                block(body, f);
            }
            Stmt::Assign { value, .. } => expr(value, f),
            Stmt::Expr(e) => expr(e, f),
        }
    }
    if let Some(tail) = &b.tail {
        expr(tail, f);
    }
}

fn expr<'a>(e: &'a Expr, f: &mut dyn FnMut(&'a Expr)) {
    match &e.kind {
        ExprKind::Call(_, items) | ExprKind::Invoke(_, items) | ExprKind::Make(_, items) | ExprKind::Tuple(items) => items.iter().for_each(|i| expr(i, f)),
        ExprKind::Field(inner, _) | ExprKind::Unary(_, inner) | ExprKind::Return(inner) => expr(inner, f),
        ExprKind::Binary(_, a, b) => {
            expr(a, f);
            expr(b, f);
        }
        ExprKind::Block(b) => block(b, f),
        ExprKind::If(cond, then, other) => {
            expr(cond, f);
            block(then, f);
            if let Some(other) = other {
                expr(other, f);
            }
        }
        ExprKind::Match(subject, arms) => {
            expr(subject, f);
            for arm in arms {
                if let Some(guard) = &arm.guard {
                    expr(guard, f);
                }
                expr(&arm.body, f);
            }
        }
        ExprKind::Int(_) | ExprKind::Str(_) | ExprKind::Bool(_) | ExprKind::Local(_) | ExprKind::Break | ExprKind::Continue => {}
    }
    f(e);
}
