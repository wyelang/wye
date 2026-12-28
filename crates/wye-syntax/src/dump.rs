//! 把语法树印成带括号的文字，给 `wye parse --ast` 和测试用。
//!
//! 每个节点是一对括号，第一个词是节点的种类：`a + b * c` 印成 `(+ a (* b c))`。
//! 这样运算符的结合方式一眼能看出来，测试里也好写。

use crate::ast::*;

/// 括号树：要么是一个词，要么是一串子树。
pub enum S {
    Atom(String),
    List(Vec<S>),
}

fn atom(s: impl Into<String>) -> S {
    S::Atom(s.into())
}

fn list(head: &str, rest: impl IntoIterator<Item = S>) -> S {
    S::List(std::iter::once(atom(head)).chain(rest).collect())
}

fn quoted(s: &str) -> S {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out += "\\\"",
            '\\' => out += "\\\\",
            '\n' => out += "\\n",
            '\r' => out += "\\r",
            '\t' => out += "\\t",
            '\0' => out += "\\0",
            c => out.push(c),
        }
    }
    atom(out + "\"")
}

fn path(segs: &[Ident]) -> S {
    atom(segs.iter().map(|s| s.name.as_str()).collect::<Vec<_>>().join("::"))
}

impl S {
    /// 印成一行。
    pub fn compact(&self) -> String {
        match self {
            S::Atom(a) => a.clone(),
            S::List(items) => format!("({})", items.iter().map(S::compact).collect::<Vec<_>>().join(" ")),
        }
    }

    /// 印成多行：一行放得下（`width` 列以内）就放一行，放不下就每个子树另起一行并缩进。
    pub fn pretty(&self, width: usize) -> String {
        let mut out = String::new();
        self.write(&mut out, 0, width);
        out
    }

    fn write(&self, out: &mut String, indent: usize, width: usize) {
        let flat = self.compact();
        let S::List(items) = self else { return out.push_str(&flat) };
        if indent + flat.chars().count() <= width || items.len() < 2 {
            return out.push_str(&flat);
        }
        out.push('(');
        items[0].write(out, indent + 1, width);
        for item in &items[1..] {
            out.push('\n');
            out.push_str(&" ".repeat(indent + 2));
            item.write(out, indent + 2, width);
        }
        out.push(')');
    }
}

/// 没有函数、没有类型、也没有引入的文件印出来就是那一项检查（和加函数之前一样）；有的话外面多一层 `(file 引入… 类型… 函数… 检查)`。
pub fn file(f: &File) -> S {
    if f.funcs.is_empty() && f.uses.is_empty() && f.types.is_empty() {
        return check(&f.check);
    }
    S::List(std::iter::once(atom("file")).chain(f.uses.iter().map(use_)).chain(f.types.iter().map(type_def)).chain(f.funcs.iter().map(func)).chain([check(&f.check)]).collect())
}

/// 模块：`(module 名字 引入… 类型… 函数…)`。
pub fn module(m: &Module) -> S {
    S::List([atom("module"), atom(&m.name)].into_iter().chain(m.uses.iter().map(use_)).chain(m.types.iter().map(type_def)).chain(m.funcs.iter().map(func)).collect())
}

/// `(struct 名字 (成员 类型)…)`、`(enum 名字 变体 (变体 类型…)…)`。
fn type_def(d: &TypeDef) -> S {
    match &d.kind {
        TypeDefKind::Struct(fields) => list("struct", [atom(&d.name.name)].into_iter().chain(fields.iter().map(|f| list(&f.name.name, [ty(&f.ty)])))),
        TypeDefKind::Enum(variants) => list("enum", [atom(&d.name.name)].into_iter().chain(variants.iter().map(|v| if v.fields.is_empty() { atom(&v.name.name) } else { list(&v.name.name, v.fields.iter().map(ty)) }))),
    }
}

fn use_(u: &Use) -> S {
    list("use", std::iter::once(atom(&u.module.name)).chain(u.names.iter().map(|n| atom(&n.name))))
}

fn func(d: &FnDef) -> S {
    let params = list("params", d.params.iter().map(|p| list(&p.name.name, p.lent.map(|_| atom("&mut")).into_iter().chain([ty(&p.ty)]).chain(p.max.map(|m| list("max", [atom(m.value.to_string())]))))));
    let contract = d.requires.iter().map(|e| list("requires", [expr(e)])).chain(d.ensures.iter().map(|e| list("ensures", [expr(e)])));
    let generics = (!d.generics.is_empty()).then(|| list("generics", d.generics.iter().map(|g| if g.eq.is_some() { list(&g.name.name, [atom("Eq")]) } else { atom(&g.name.name) })));
    let recur = d.decreases.iter().map(|name| list("decreases", [atom(&name.name)])).chain(d.calls.iter().map(|c| list("calls", [atom(c.value.to_string()), list("else", [expr(&c.otherwise)])])));
    let head = [atom(&d.name.name)].into_iter().chain(generics).chain([params, list("->", [ty(&d.ret)].into_iter().chain(d.ret_max.map(|m| list("max", [atom(m.value.to_string())]))))]).chain(contract).chain(recur);
    match d.axiom {
        Some(axiom) => list("axiom", head.chain([list("steps", [atom(axiom.steps.to_string())])])),
        None => list("fn", head.chain([block(&d.body)])),
    }
}

fn check(c: &Check) -> S {
    let params = (!c.params.is_empty()).then(|| list("params", c.params.iter().map(|p| match &p.out {
        Some((_, t)) => list(&p.name.name, [atom("&mut"), ty(t)]),
        None => list(&p.name.name, [atom(p.max.to_string())]),
    })));
    list(if c.probe { "probe" } else if c.fix { "fix" } else { "check" }, [atom(&c.name.name)].into_iter().chain(params).chain([list("->", [ty(&c.ret)])]).chain(c.contract.iter().map(clause)).chain([block(&c.body)]))
}

fn clause(c: &Clause) -> S {
    match &c.kind {
        ClauseKind::Reads(paths) => list("reads", paths.iter().map(|p| quoted(&p.value))),
        ClauseKind::Stats(paths) => list("stats", paths.iter().map(|p| quoted(&p.value))),
        ClauseKind::Tightens(paths) => list("tightens", paths.iter().map(|p| quoted(&p.value))),
        ClauseKind::Demotes(paths) => list("demotes", paths.iter().map(|p| quoted(&p.value))),
        ClauseKind::Sees(facts) => list("sees", facts.iter().map(|f| atom(&f.name))),
        ClauseKind::Budget(items) => list(
            "budget",
            items.iter().map(|i| {
                let what = match i.kind {
                    BudgetKind::Steps => "steps",
                    BudgetKind::Bytes => "bytes",
                };
                list(what, [atom(i.value.to_string())])
            }),
        ),
        ClauseKind::Total => list("total", []),
    }
}

pub fn ty(t: &Type) -> S {
    match &t.kind {
        TypeKind::Named { name, args } if args.is_empty() => atom(&name.name),
        TypeKind::Named { name, args } => list(&name.name, args.iter().map(ty)),
        TypeKind::Tuple(items) => list("tuple", items.iter().map(ty)),
        TypeKind::Array { item, max } => list("array", [ty(item), atom(max.value.to_string())]),
    }
}

pub fn block(b: &Block) -> S {
    list("block", b.stmts.iter().map(stmt).chain(b.tail.iter().map(|e| list("value", [expr(e)]))))
}

fn stmt(s: &Stmt) -> S {
    match &s.kind {
        StmtKind::Let { mutable, pat: p, ty: t, init, else_ } => {
            let head = match (mutable, else_.is_some()) {
                (true, _) => "let-mut",
                (false, true) => "let-else",
                (false, false) => "let",
            };
            list(head, [pat(p)].into_iter().chain(t.iter().map(|t| list(":", [ty(t)]))).chain([expr(init)]).chain(else_.iter().map(block)))
        }
        StmtKind::For { pat: p, iter, body } => {
            let it = match iter {
                Iter::Expr(e) => expr(e),
                Iter::Range { lo, hi } => list("range", [expr(lo), expr(hi)]),
            };
            list("for", [pat(p), it, block(body)])
        }
        StmtKind::Assign { target, op, value } => {
            let op = match op {
                AssignOp::Set => "=",
                AssignOp::Add => "+=",
                AssignOp::Sub => "-=",
                AssignOp::Mul => "*=",
            };
            list(op, [atom(&target.name), expr(value)])
        }
        StmtKind::Put { target, index, value } => list("put", [atom(&target.name), expr(index), expr(value)]),
        StmtKind::Expr(e) => expr(e),
    }
}

fn args(items: &[Arg]) -> impl Iterator<Item = S> + '_ {
    items.iter().map(|a| match &a.name {
        Some(name) => list(&format!("{}:", name.name), [expr(&a.value)]),
        None => expr(&a.value),
    })
}

pub fn expr(e: &Expr) -> S {
    match &e.kind {
        ExprKind::Int(n) => atom(n.to_string()),
        ExprKind::Str(s) => quoted(s),
        ExprKind::Bool(b) => atom(b.to_string()),
        ExprKind::Path(segs) => path(segs),
        ExprKind::Unary { op, expr: inner } => list(if *op == UnOp::Not { "!" } else { "neg" }, [expr(inner)]),
        ExprKind::Binary { op, lhs, rhs } => list(op.symbol(), [expr(lhs), expr(rhs)]),
        ExprKind::Call { callee, args: a } => list("call", [path(callee)].into_iter().chain(args(a))),
        ExprKind::MethodCall { recv, name, args: a } => list(&format!(".{}", name.name), [expr(recv)].into_iter().chain(args(a))),
        ExprKind::Field { recv, name } => list("field", [expr(recv), atom(&name.name)]),
        ExprKind::Tuple(items) => list("tuple", items.iter().map(expr)),
        ExprKind::Lend(id) => list("lend", [atom(&id.name)]),
        ExprKind::Array(items) => list("array", items.iter().map(expr)),
        ExprKind::Index { recv, index } => list("index", [expr(recv), expr(index)]),
        ExprKind::Record { name, fields } => list("record", [atom(&name.name)].into_iter().chain(fields.iter().map(|f| list(&format!("{}:", f.name.name), [expr(&f.value)])))),
        ExprKind::Block(b) => block(b),
        ExprKind::If { cond, then, else_ } => list("if", [expr(cond), block(then)].into_iter().chain(else_.iter().map(|e| expr(e)))),
        ExprKind::Match { scrutinee, arms } => list(
            "match",
            [expr(scrutinee)].into_iter().chain(arms.iter().map(|a| list("arm", [pat(&a.pat)].into_iter().chain(a.guard.iter().map(|g| list("if", [expr(g)]))).chain([expr(&a.body)])))),
        ),
        ExprKind::Return(value) => list("return", value.iter().map(|v| expr(v))),
        ExprKind::Break => atom("break"),
        ExprKind::Continue => atom("continue"),
    }
}

pub fn pat(p: &Pat) -> S {
    match &p.kind {
        PatKind::Wild => atom("_"),
        PatKind::Bind(id) => atom(&id.name),
        PatKind::Int { value, negative } => atom(format!("{}{value}", if *negative { "-" } else { "" })),
        PatKind::Str(s) => quoted(s),
        PatKind::Bool(b) => atom(b.to_string()),
        PatKind::Variant { path: p, args } if args.is_empty() => path(p),
        PatKind::Variant { path: p, args } => S::List([path(p)].into_iter().chain(args.iter().map(pat)).collect()),
        PatKind::Tuple(items) => list("tuple", items.iter().map(pat)),
        PatKind::Or(alts) => list("|", alts.iter().map(pat)),
        PatKind::Record { name, fields } => list("record", [atom(&name.name)].into_iter().chain(fields.iter().map(|f| list(&format!("{}:", f.name.name), [pat(&f.pat)])))),
    }
}
