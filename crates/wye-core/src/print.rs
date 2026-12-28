//! 把核心表示印成文字，给 `wye check --core` 和测试用。
//!
//! 变量印成 `$编号`，类型见最前面的 `locals`。块、if、match 后面紧跟着的是它的类型。
//! 自己定义的类型印成 `%编号`，定义见最前面的 `types`；它的第几种情况、第几个成员印成 `.编号`。
//! 只是给人看的。下发给节点的程序包是另一种格式，见 `pack.rs`。

use crate::ir::*;
use crate::sexp::S;
use crate::stdlib::{Field, Variant};
use crate::ty::Ty;

pub fn program(p: &Program) -> S {
    let locals = p.locals.iter().enumerate().map(|(i, l)| {
        let mut items = vec![S::atom(&l.name), ty(&l.ty)];
        if l.mutable {
            items.push(S::atom("mut"));
        }
        S::list(&format!("${i}"), items)
    });
    // 自己定义的类型：名字、是 struct 还是 enum，然后每种情况一项（名字和各个成员的类型）。
    let types = (!p.types.is_empty()).then(|| {
        S::list(
            "types",
            p.types.iter().map(|d| {
                let variants = d.variants().iter().map(|v| S::list(if v.name.is_empty() { "_" } else { &v.name }, v.fields.iter().map(ty)));
                S::list(&format!("%{}", d.id()), [S::atom(if d.name().is_empty() { "_" } else { d.name() }), S::atom(if d.record() { "struct" } else { "enum" })].into_iter().chain(variants))
            }),
        )
    });
    let head = if p.is_probe() {
        // 往外面给的缓冲区里写的，另有一项：各是哪种成员、最多几个。
        let outs = (p.outs != 0).then(|| S::list("outs", p.out_ids().map(|id| p.locals.get(id as usize).map_or_else(|| S::atom("?"), |l| ty(&l.ty)))));
        S::list("probe", [S::atom(&p.name), S::list("params", p.params.iter().map(|max| S::atom(max.to_string())))].into_iter().chain(outs).chain([ty(&p.ret)]))
    } else {
        S::list(if p.is_fix() { "fix" } else { "check" }, [S::atom(&p.name)])
    };
    let starts = p.starts().unwrap_or_default();
    let funcs = p.funcs.iter().enumerate().map(|(k, f)| {
        let params = starts.get(k).map_or(0..0, |s| *s..s.saturating_add(f.params)).map(local);
        let contract = f.contract.as_ref().map(|c| {
            let needs = c.needs.iter().map(|n| match n {
                Need::Any => S::atom("_"),
                Need::Within(lo, hi) => S::list("within", [S::atom(lo.to_string()), S::atom(hi.to_string())]),
                Need::Max(max) => S::list("max", [S::atom(max.to_string())]),
                Need::Buffer => S::atom("lent"),
            });
            let ensures = c.ensures.map(|p| S::list("ensures", [S::atom(p.lo.to_string()), S::atom(p.hi.to_string())]));
            // 关系印成“各项加起来 ≤ 0”：参数是 p0、p1……，结果是 result。
            let rel = |r: &Rel| {
                let terms = r.terms.iter().map(|(i, c)| S::list(&format!("p{i}"), [S::atom(c.to_string())]));
                let result = (r.result != 0).then(|| S::list("result", [S::atom(r.result.to_string())]));
                S::list("<=0", terms.chain(result).chain([S::atom(r.constant.to_string())]))
            };
            let relations = (!c.relations.is_empty()).then(|| S::list("requires", c.relations.iter().map(rel)));
            let promises = (!c.promises.is_empty()).then(|| S::list("promises", c.promises.iter().map(rel)));
            S::list("contract", [S::list("needs", needs)].into_iter().chain(ensures).chain(relations).chain(promises))
        });
        let head = [S::atom(format!("#{k}")), S::atom(&f.name), S::list("params", params), ty(&f.ret)].into_iter().chain(contract);
        match f.outside {
            // 公理没有函数体：印出来的是它的契约，和调用一次记多少步。
            Some(outside) => S::list("axiom", head.chain(outside.max.map(|max| S::list("max", [S::atom(max.to_string())]))).chain([S::list("steps", [S::atom(outside.steps.to_string())])])),
            // 调用自己的函数：哪个参数是深度、最多走几遍、走完了交什么，印在函数体前面。
            None => {
                let recur = f.recur.as_ref().map(|r| S::list("recur", [S::list("decreases", [S::atom(format!("p{}", r.depth))]), S::list("calls", [S::atom(r.calls.to_string())]), S::list("else", [expr(&r.otherwise)])]));
                S::list("fn", head.chain(recur).chain([block(&f.body)]))
            }
        }
    });
    // 理由：说的是第几个表达式、是什么，然后是 mu 和（第几条关系，乘数）。
    let proofs = (!p.proofs.is_empty()).then(|| {
        S::list(
            "proofs",
            p.proofs.iter().map(|proof| {
                let what = match proof.what {
                    What::Upper => "upper".to_string(),
                    What::Lower => "lower".to_string(),
                    What::Span => "span".to_string(),
                    What::Requires(k) => format!("requires-{k}"),
                    What::Ensures(k) => format!("ensures-{k}"),
                    What::Index => "index".to_string(),
                    What::Room => "room".to_string(),
                    What::Place => "place".to_string(),
                    What::Kept(k) => format!("kept-{k}"),
                };
                S::list(&format!("@{}", proof.node), [S::atom(what), S::atom(proof.mu.to_string())].into_iter().chain(proof.terms.iter().map(cited)))
            }),
        )
    });
    // 不变式：挂在第几个表达式（循环的结尾）上，“各项加起来 ≤ 0”，然后是进循环时成立的理由。
    let invariants = (!p.invariants.is_empty()).then(|| {
        S::list(
            "invariants",
            p.invariants.iter().map(|inv| {
                let terms = inv.terms.iter().map(|(id, c)| S::list(&format!("${id}"), [S::atom(c.to_string())]));
                let held = S::list("<=0", terms.chain([S::atom(inv.constant.to_string())]));
                S::list(&format!("@{}", inv.node), [held, S::atom(inv.mu.to_string())].into_iter().chain(inv.by.iter().map(cited)))
            }),
        )
    });
    S::list("core", [S::atom(p.version().to_string()), head, contract(&p.contract)].into_iter().chain(types).chain([S::list("locals", locals)]).chain(funcs).chain([block(&p.body)]).chain(proofs).chain(invariants))
}

/// 理由里用到的一条：`k3` 是记下的第 3 条关系，`i3` 是不变式表里的第 3 条；后面是乘数。
fn cited((fact, by): &(u32, u64)) -> S {
    let name = if fact & crate::rules::HELD == 0 { format!("k{fact}") } else { format!("i{}", fact & !crate::rules::HELD) };
    S::list(&name, [S::atom(by.to_string())])
}

fn contract(c: &Contract) -> S {
    let mut items = Vec::new();
    if !c.reads.is_empty() {
        items.push(S::list("reads", c.reads.iter().map(|g| S::quoted(&g.path))));
    }
    if !c.stats.is_empty() {
        items.push(S::list("stats", c.stats.iter().map(|g| S::quoted(&g.path))));
    }
    if !c.tightens.is_empty() {
        items.push(S::list("tightens", c.tightens.iter().map(|g| S::quoted(&g.path))));
    }
    if !c.demotes.is_empty() {
        items.push(S::list("demotes", c.demotes.iter().map(|g| S::quoted(&g.path))));
    }
    if c.ports.is_some() || c.procs.is_some() {
        items.push(S::list("sees", c.ports.map(|_| S::atom("ports")).into_iter().chain(c.procs.map(|_| S::atom("procs")))));
    }
    if c.steps.is_some() || c.bytes.is_some() {
        let steps = c.steps.map(|n| S::list("steps", [S::atom(n.value.to_string())]));
        let bytes = c.bytes.map(|n| S::list("bytes", [S::atom(n.value.to_string())]));
        items.push(S::list("budget", steps.into_iter().chain(bytes)));
    }
    if c.total {
        items.push(S::list("total", []));
    }
    S::list("contract", items)
}

pub fn ty(t: &Ty) -> S {
    match t {
        Ty::Option(inner) => S::list("Option", [ty(inner)]),
        Ty::Result(ok, err) => S::list("Result", [ty(ok), ty(err)]),
        Ty::Seq(item) => S::list("Seq", [ty(item)]),
        Ty::Array(item, max) => S::list("Array", [ty(item), S::atom(max.to_string())]),
        Ty::Tuple(items) => S::list("Tuple", items.iter().map(ty)),
        Ty::Unit => S::atom("Unit"),
        Ty::Def(d) => S::atom(format!("%{}", d.id())),
        plain => S::atom(plain.head()),
    }
}

pub fn block(b: &Block) -> S {
    S::list("block", [ty(&b.ty)].into_iter().chain(b.stmts.iter().map(stmt)).chain(b.tail.iter().map(|e| S::list("value", [expr(e)]))))
}

fn variant(v: Variant) -> String {
    match v {
        Variant::Of(k) => format!(".{k}"),
        v => v.name().to_string(),
    }
}

fn local(id: LocalId) -> S {
    S::atom(format!("${id}"))
}

fn stmt(s: &Stmt) -> S {
    match s {
        Stmt::Let { pat: p, init, else_: None } => S::list("let", [pat(p), expr(init)]),
        Stmt::Let { pat: p, init, else_: Some(other) } => S::list("let-else", [pat(p), expr(init), block(other)]),
        Stmt::For { pat: p, iter, body, .. } => {
            let it = match iter {
                Iter::Range(lo, hi) => S::list("range", [expr(lo), expr(hi)]),
                Iter::Each(e) => S::list("each", [expr(e)]),
            };
            S::list("for", [pat(p), it, block(body)])
        }
        Stmt::Assign { local: id, value } => S::list("set", [local(*id), expr(value)]),
        Stmt::Push { local: id, value } => S::list("push", [local(*id), expr(value)]),
        Stmt::Put { local: id, index, value } => S::list("put", [local(*id), expr(index), expr(value)]),
        Stmt::Expr(e) => expr(e),
    }
}

pub fn expr(e: &Expr) -> S {
    match &e.kind {
        ExprKind::Int(n) => S::atom(n.to_string()),
        ExprKind::Str(s) => S::quoted(s),
        ExprKind::Bool(b) => S::atom(b.to_string()),
        ExprKind::Local(id) => local(*id),
        ExprKind::Call(f, args) => S::list("call", [S::atom(f.name())].into_iter().chain(args.iter().map(expr))),
        ExprKind::Lend(id) => S::list("lend", [S::atom(format!("${id}"))]),
        ExprKind::Invoke(k, args) => S::list("invoke", [S::atom(format!("#{k}"))].into_iter().chain(args.iter().map(expr))),
        // 变体的值总是写明类型：单看 `None` 看不出是哪一种 Option。
        ExprKind::Make(v, args) => S::list("make", [S::atom(variant(*v)), ty(&e.ty)].into_iter().chain(args.iter().map(expr))),
        ExprKind::Field(recv, Field::Part(i)) => S::list("field", [S::atom(format!(".{i}")), expr(recv)]),
        ExprKind::Field(recv, field) => S::list("field", [S::atom(field.name()), expr(recv)]),
        ExprKind::Array(items) => S::list("array", items.iter().map(expr)),
        ExprKind::Index(id, index) => S::list("index", [local(*id), expr(index)]),
        ExprKind::Unary(op, inner) => S::list(if *op == UnOp::Not { "!" } else { "neg" }, [expr(inner)]),
        ExprKind::Binary(op, lhs, rhs) => S::list(op.symbol(), [expr(lhs), expr(rhs)]),
        ExprKind::Tuple(items) => S::list("tuple", items.iter().map(expr)),
        ExprKind::Block(b) => block(b),
        ExprKind::If(cond, then, other) => S::list("if", [ty(&e.ty), expr(cond), block(then)].into_iter().chain(other.iter().map(|o| expr(o)))),
        ExprKind::Match(scrutinee, arms) => S::list(
            "match",
            [ty(&e.ty), expr(scrutinee)].into_iter().chain(arms.iter().map(|a| S::list("arm", [pat(&a.pat)].into_iter().chain(a.guard.iter().map(|g| S::list("if", [expr(g)]))).chain([expr(&a.body)])))),
        ),
        ExprKind::Return(value) => S::list("return", [expr(value)]),
        ExprKind::Break => S::atom("break"),
        ExprKind::Continue => S::atom("continue"),
    }
}

pub fn pat(p: &Pat) -> S {
    match p {
        Pat::Wild => S::atom("_"),
        Pat::Bind(id) => local(*id),
        Pat::Int(n) => S::atom(n.to_string()),
        Pat::Str(s) => S::quoted(s),
        Pat::Bool(b) => S::atom(b.to_string()),
        Pat::Variant(v, args) if args.is_empty() => S::atom(variant(*v)),
        Pat::Variant(v, args) => S::list(&variant(*v), args.iter().map(pat)),
        Pat::Tuple(items) => S::list("tuple", items.iter().map(pat)),
        Pat::Or(alts) => S::list("|", alts.iter().map(pat)),
    }
}
