//! 把程序里的每个表达式走一遍。
//!
//! 顺序是“先里后外、先左后右”：一个调用的参数先于这个调用本身，前一句先于后一句——也就是程序执行时的先后。
//! 后面几层“看一看程序里调用了什么”都用它，免得每一层自己写一遍递归、漏掉某个角落。

use std::collections::HashMap;

use crate::ir::{Block, Expr, ExprKind, Iter, LocalId, Program, Stmt};
use crate::ty::Ty;

/// 对程序里的每个表达式调用一次 `f`：先是各个函数里的，再是程序体里的。
///
/// 调用自己的函数（[`crate::ir::Recur`]）另有一个“次数用完以后交出的值”，紧跟在它的函数体后面走。
pub fn exprs<'a>(program: &'a Program, f: &mut dyn FnMut(&'a Expr)) {
    for func in &program.funcs {
        block(&func.body, false, &mut |e, _| f(e), &mut |_| {});
        if let Some(recur) = &func.recur {
            expr(&recur.otherwise, false, &mut |e, _| f(e), &mut |_| {});
        }
    }
    block(&program.body, false, &mut |e, _| f(e), &mut |_| {});
}

/// 对程序里每个表达式、每个块的类型调用一次 `f`（变量的类型、函数的返回类型不在里面）。
pub fn types<'a>(program: &'a Program, f: &mut dyn FnMut(&'a Ty)) {
    let mut seen: Vec<&'a Ty> = Vec::new();
    {
        let mut of_block = |b: &'a Block| seen.push(&b.ty);
        // 次数用完以后交出的值是写死的，里面没有块。
        program.funcs.iter().for_each(|func| block(&func.body, false, &mut |_, _| {}, &mut of_block));
        block(&program.body, false, &mut |_, _| {}, &mut of_block);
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
    block(body, false, &mut |e, _| f(e), &mut |_| {});
}

/// 只走这一个表达式（连同它里面的）。
pub fn exprs_of<'a>(e: &'a Expr, f: &mut dyn FnMut(&'a Expr)) {
    expr(e, false, &mut |e, _| f(e), &mut |_| {});
}

/// 和 [`exprs_in`] 一样，另外告诉 `f` 这个表达式在不在某个循环的里面。
/// `for x in 式子 { … }` 的那个式子只算一次，不在这个循环里面；花括号里的才在。
/// “动作不能写在循环里”（一次执行里每个动作最多做一次）就是照它核对的。
pub fn exprs_and_loops<'a>(body: &'a Block, f: &mut dyn FnMut(&'a Expr, bool)) {
    block(body, false, f, &mut |_| {});
}

/// 这一段代码里的每个赋值语句（`x = …`，`x += …` 也是；往缓冲区里加一个也算——它的长度变了）：给哪个变量赋值，各调用一次 `f`。
/// 把缓冲区借给一次调用也算：回来的时候它的长度也许变了。改缓冲区里的一个成员不算：长度没变，关系里说的只有长度。
/// 调用到的函数不跟进去——函数改得了的，只有借给它的缓冲区。
pub fn assigned_in(body: &Block, f: &mut dyn FnMut(LocalId)) {
    let mut lent = Vec::new();
    block(body, false, &mut |e, _| lent_here(e, &mut lent), &mut |b| assigned_here(b, f));
    lent.into_iter().for_each(f);
}

/// 和 [`assigned_in`] 一样，看的是一个表达式里面（它里面有花括号、有借出去的缓冲区，才可能有赋值）。
pub fn assigned(e: &Expr, f: &mut dyn FnMut(LocalId)) {
    let mut lent = Vec::new();
    expr(e, false, &mut |e, _| lent_here(e, &mut lent), &mut |b| assigned_here(b, f));
    lent.into_iter().for_each(f);
}

fn lent_here(e: &Expr, lent: &mut Vec<LocalId>) {
    if let ExprKind::Lend(id) = &e.kind {
        lent.push(*id);
    }
}

fn assigned_here(b: &Block, f: &mut dyn FnMut(LocalId)) {
    for s in &b.stmts {
        if let Stmt::Assign { local, .. } | Stmt::Push { local, .. } = s {
            f(*local);
        }
    }
}

/// `g` 是每个块都要过一遍的。`inside`：这个块在不在某个循环里面。
fn block<'a>(b: &'a Block, inside: bool, f: &mut dyn FnMut(&'a Expr, bool), g: &mut dyn FnMut(&'a Block)) {
    g(b);
    for s in &b.stmts {
        match s {
            Stmt::Let { init, else_, .. } => {
                expr(init, inside, f, g);
                if let Some(b) = else_ {
                    block(b, inside, f, g);
                }
            }
            Stmt::For { iter, body, .. } => {
                match iter {
                    Iter::Range(lo, hi) => {
                        expr(lo, inside, f, g);
                        expr(hi, inside, f, g);
                    }
                    Iter::Each(e) => expr(e, inside, f, g),
                }
                block(body, true, f, g);
            }
            Stmt::Assign { value, .. } | Stmt::Push { value, .. } => expr(value, inside, f, g),
            Stmt::Put { index, value, .. } => {
                expr(index, inside, f, g);
                expr(value, inside, f, g);
            }
            Stmt::Expr(e) => expr(e, inside, f, g),
        }
    }
    if let Some(tail) = &b.tail {
        expr(tail, inside, f, g);
    }
}

fn expr<'a>(e: &'a Expr, inside: bool, f: &mut dyn FnMut(&'a Expr, bool), g: &mut dyn FnMut(&'a Block)) {
    match &e.kind {
        ExprKind::Call(_, items) | ExprKind::Invoke(_, items) | ExprKind::Make(_, items) | ExprKind::Tuple(items) | ExprKind::Array(items) => items.iter().for_each(|i| expr(i, inside, f, g)),
        ExprKind::Field(inner, _) | ExprKind::Unary(_, inner) | ExprKind::Return(inner) | ExprKind::Index(_, inner) => expr(inner, inside, f, g),
        ExprKind::Binary(_, a, b) => {
            expr(a, inside, f, g);
            expr(b, inside, f, g);
        }
        ExprKind::Block(b) => block(b, inside, f, g),
        ExprKind::If(cond, then, other) => {
            expr(cond, inside, f, g);
            block(then, inside, f, g);
            if let Some(other) = other {
                expr(other, inside, f, g);
            }
        }
        ExprKind::Match(subject, arms) => {
            expr(subject, inside, f, g);
            for arm in arms {
                if let Some(guard) = &arm.guard {
                    expr(guard, inside, f, g);
                }
                expr(&arm.body, inside, f, g);
            }
        }
        ExprKind::Int(_) | ExprKind::Str(_) | ExprKind::Bool(_) | ExprKind::Local(_) | ExprKind::Lend(_) | ExprKind::Break | ExprKind::Continue => {}
    }
    f(e, inside);
}
