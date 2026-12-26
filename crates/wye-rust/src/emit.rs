//! 逐句翻译。每个表达式都自带括号，不去想优先级。

use chitin::Admitted;
use wye_core::ir::{BinOp, Block, Expr, ExprKind, Iter, LocalId, Pat, Program, Stmt, UnOp};
use wye_core::stdlib::{Func, Variant};
use wye_core::ty::Ty;

type R<T> = Result<T, String>;

/// Rust 的保留字里，Wye 可能拿来当名字的那些：写成 `r#…`。
const KEYWORDS: [&str; 45] = [
    "as", "async", "await", "break", "const", "continue", "dyn", "else", "enum", "extern", "false", "fn", "for", "gen", "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref", "return", "static", "struct",
    "trait", "true", "type", "unsafe", "use", "where", "while", "abstract", "become", "box", "do", "final", "macro", "override", "priv", "try", "typeof",
];

fn function(name: &str) -> R<String> {
    match name {
        "self" | "super" | "crate" | "_" | "unsized" | "virtual" | "yield" => Err(format!("探针不能叫 {name}：Rust 里这个词有别的意思")),
        _ if !name.starts_with(|c: char| c.is_ascii_lowercase() || c == '_') || !plain(name) => Err(format!("探针的名字 {name:?} 不能当 Rust 的函数名")),
        _ if KEYWORDS.contains(&name) => Ok(format!("r#{name}")),
        _ => Ok(name.to_string()),
    }
}

fn plain(name: &str) -> bool {
    !name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

/// 写进注释里的文字：只留一行。
fn comment(text: &str) -> String {
    text.chars().map(|c| if c.is_control() { ' ' } else { c }).collect()
}

/// 这个探针在生成的文件里占了哪些函数名：它自己的，加上它定义的各个函数的。公理不占：它们在别处。
pub fn names(p: &Program) -> Vec<String> {
    let e = Emit { p, axioms: "" };
    std::iter::once(p.name.clone()).chain((0..).zip(&p.funcs).filter(|(_, f)| f.outside.is_none()).map(|(k, _)| e.helper(k))).collect()
}

/// 这个探针用到的公理，在 Rust 里各该是什么样的函数：`pub fn in_net(addr: &str, net: &str) -> bool`。
///
/// 交出文字的写成 `pub fn host<'a>(url: &'a str) -> Option<&'a str>`：交出来的文字和收到的文字是同一个生命期，
/// 所以它只能是从收到的文字里切出来的一段，或者一段写死的文字——外面的代码造不出一段新的文字交回来。
/// 一段文字都不收的，交出来的只能是写死的：`&'static str`。
pub fn axioms(p: &Program) -> R<Vec<String>> {
    let starts = p.starts().ok_or("函数的变量个数和变量表对不上")?;
    let mut out = Vec::new();
    for (k, f) in p.axioms() {
        let hands_text = f.ret.has_text();
        let mut params = Vec::new();
        let mut takes_text = false;
        for i in 0..f.params {
            let local = starts.get(k).and_then(|s| p.locals.get((s + i) as usize)).ok_or("公理的参数不在变量表里")?;
            let name = if plain(&local.name) && !KEYWORDS.contains(&local.name.as_str()) { local.name.clone() } else { format!("p{i}") };
            takes_text |= local.ty.has_text();
            let written = ty(&local.ty)?;
            params.push(format!("{name}: {}", if hands_text { written } else { written.replace("&'a str", "&str") }));
        }
        let (generics, ret) = match (hands_text, takes_text) {
            (true, true) => ("<'a>", ty(&f.ret)?),
            (true, false) => ("", ty(&f.ret)?.replace("&'a str", "&'static str")),
            (false, _) => ("", ty(&f.ret)?),
        };
        out.push(format!("pub fn {}{generics}({}) -> {ret}", function(&f.name)?, params.join(", ")));
    }
    Ok(out)
}

/// `value` 这个值（类型是 `t`）里的每一段文字都不超过 `max` 字节：写成 Rust 里的一个条件。里面没有文字就没有条件可写。
/// `value` 得是一个名字；`depth` 只是用来给里面的名字编号的。
fn within(t: &Ty, value: &str, max: u64, depth: usize) -> Option<String> {
    let inner = |t: &Ty, name: String| within(t, &name, max, depth + 1).map(|cond| (name, cond));
    match t {
        Ty::Str => Some(format!("{value}.len() <= {max}usize")),
        Ty::Option(item) => inner(item, format!("t{depth}")).map(|(name, cond)| format!("(match &{value} {{ Some({name}) => {cond}, None => true }})")),
        Ty::Result(ok, err) => {
            let (ok, err) = (inner(ok, format!("t{depth}")), inner(err, format!("t{depth}")));
            if ok.is_none() && err.is_none() {
                return None;
            }
            let arm = |side: Option<(String, String)>| side.map_or(("_".to_string(), "true".to_string()), |(name, cond)| (name, cond));
            let ((ok_name, ok_cond), (err_name, err_cond)) = (arm(ok), arm(err));
            Some(format!("(match &{value} {{ Ok({ok_name}) => {ok_cond}, Err({err_name}) => {err_cond} }})"))
        }
        Ty::Tuple(items) => {
            let parts: Vec<Option<(String, String)>> = items.iter().enumerate().map(|(i, item)| inner(item, format!("t{depth}_{i}"))).collect();
            if parts.iter().all(Option::is_none) {
                return None;
            }
            let names: Vec<&str> = parts.iter().map(|part| part.as_ref().map_or("_", |(name, _)| name.as_str())).collect();
            let conds: Vec<&str> = parts.iter().flatten().map(|(_, cond)| cond.as_str()).collect();
            Some(format!("(match &{value} {{ ({}) => {} }})", names.join(", "), conds.join(" && ")))
        }
        _ => None,
    }
}

/// `axioms` 是生成的代码里去哪里找公理：一个模块的路径，比如 `super::axioms`。
pub fn probe(file: &str, admitted: &Admitted, axioms: &str) -> R<String> {
    let p = admitted.program();
    let e = Emit { p, axioms };
    let (name, ret) = (function(&p.name)?, ty(&p.ret)?);
    let params: Vec<String> = (0..).take(p.params.len()).map(|i| format!("{}: &'a str", e.var(i))).collect();
    let mut out = format!("/// 来自 {}。最坏 {} 步（契约给了 {}）。\n", comment(file), admitted.steps(), p.contract.steps.map_or(0, |l| l.value));
    // 用了公理的探针：写明信了什么。它们的步数是照程序里写的数记的，结果每次都照契约再看一眼。
    for axiom in wye_core::outside::written(p) {
        out += &format!("///\n/// 信着的、没有核对的外面的代码（在 `{axioms}` 里）：{}\n", comment(&axiom.line()));
    }
    out += &format!("pub fn {name}<'a>({}) -> Result<{ret}, Refused> {{\n", params.join(", "));
    for (i, max) in (0..).zip(&p.params) {
        out += &format!("    if {}.len() > {max} {{\n        return Err(Refused::TooLong);\n    }}\n", e.var(i));
    }
    out += &format!("    Ok({})\n}}\n", e.block(&p.body, 1)?);
    // 探针自己定义的函数：各写成一个不公开的函数，名字前面带着探针的名字（一个文件里可以有好几个探针）。
    let starts = p.starts().ok_or("函数的变量个数和变量表对不上")?;
    for ((k, f), start) in (0..).zip(&p.funcs).zip(starts) {
        // 公理的函数体不在这里。
        if f.outside.is_some() {
            continue;
        }
        let mut params = Vec::new();
        for id in start..start.saturating_add(f.params) {
            let local = p.locals.get(id as usize).ok_or("函数的参数不在变量表里")?;
            params.push(format!("{}: {}", e.var(id), ty(&local.ty)?));
        }
        out += &format!("\nfn {}<'a>({}) -> Result<{}, Refused> {{\n    Ok({})\n}}\n", e.helper(k), params.join(", "), ty(&f.ret)?, e.block(&f.body, 1)?);
    }
    Ok(out)
}

fn ty(t: &Ty) -> R<String> {
    Ok(match t {
        Ty::Int => "i64".into(),
        Ty::Bool => "bool".into(),
        Ty::Str => "&'a str".into(),
        Ty::Unit => "()".into(),
        Ty::Option(t) => format!("Option<{}>", ty(t)?),
        Ty::Result(t, e) => format!("Result<{}, {}>", ty(t)?, ty(e)?),
        Ty::Tuple(items) => format!("({})", items.iter().map(ty).collect::<R<Vec<_>>>()?.join(", ")),
        Ty::Array(item, _) => format!("Vec<{}>", ty(item)?),
        // 探针里的一串值只可能是从文字里切出来的。
        Ty::Seq(item) if **item == Ty::Str => "rt::Pieces<'a>".into(),
        Ty::Never | Ty::Finding | Ty::Outcome | Ty::Change | Ty::FsError | Ty::Listener | Ty::Proc | Ty::Seq(_) | Ty::Param(_) => return Err(format!("生成的 Rust 里没有 {t} 这种值")),
    })
}

fn int(n: i64) -> String {
    match n {
        i64::MIN => "i64::MIN".into(),
        n => format!("{n}i64"),
    }
}

struct Emit<'a> {
    p: &'a Program,
    /// 去哪里找公理：一个模块的路径。
    axioms: &'a str,
}

impl Emit<'_> {
    /// 变量名后面都带着编号：不会重名，也不会撞上 Rust 的保留字。
    fn var(&self, id: LocalId) -> String {
        match self.p.locals.get(id as usize) {
            Some(l) if plain(&l.name) && !l.name.starts_with(|c: char| c.is_ascii_digit()) => format!("{}_{id}", l.name),
            _ => format!("v_{id}"),
        }
    }

    /// 探针用到的第 `k` 个函数在 Rust 里叫什么：它自己定义的是“探针名__函数名”，
    /// 从模块引入的是“探针名__模块名__函数名”。
    ///
    /// 泛型函数照着类型出的那一份（名字是 `or<Int>` 这样）叫“探针名__函数名__t编号”：
    /// 类型写不进名字里，编号是它在这个探针的函数里排第几，不会重。
    fn helper(&self, k: u32) -> String {
        let Some(f) = self.p.funcs.get(k as usize) else { return format!("{}__f{k}", self.p.name) };
        let (base, instance) = match f.name.split_once('<') {
            Some((base, _)) => (base, true),
            None => (f.name.as_str(), false),
        };
        match (base.split("::").all(plain), instance) {
            (true, false) => format!("{}__{}", self.p.name, base.replace("::", "__")),
            (true, true) => format!("{}__{}__t{k}", self.p.name, base.replace("::", "__")),
            (false, _) => format!("{}__f{k}", self.p.name),
        }
    }

    /// 调用第 `k` 个函数，它是一条公理：调用外面那个同名的函数，交出来的值照契约再看一眼。
    ///
    /// 参数先各放进一个变量里：看保证的时候还要用，不能算两遍。不守保证就没有结果——
    /// 后面的算术、下标都是照着“它守契约”核对的。交出来的文字最长多少也是它保证的：扫这段文字的步数是照那个数算的。
    fn outside(&self, k: u32, f: &wye_core::ir::Function, args: &[String]) -> R<String> {
        let call = |args: &[String]| Ok::<_, String>(format!("{}::{}({})", self.axioms, function(&f.name)?, args.join(", ")));
        let short = f.outside.and_then(|o| o.max).and_then(|max| within(&f.ret, "r", max, 0));
        let promised = f.contract.as_ref().filter(|c| c.ensures.is_some() || !c.promises.is_empty());
        if promised.is_none() && short.is_none() {
            return call(args);
        }
        let empty = wye_core::ir::FnContract { needs: Vec::new(), ensures: None, relations: Vec::new(), promises: Vec::new() };
        let c = promised.unwrap_or(&empty);
        let names: Vec<String> = (0..args.len()).map(|i| format!("a{k}_{i}")).collect();
        let mut out = String::from("({ ");
        for (name, arg) in names.iter().zip(args) {
            out += &format!("let {name} = {arg}; ");
        }
        let mut conds = Vec::new();
        if let Some(p) = &c.ensures {
            conds.push(format!("r >= {} && r <= {}", int(p.lo), int(p.hi)));
        }
        for rel in &c.promises {
            let mut terms = vec![format!("({}, r)", int(rel.result))];
            for (i, coef) in &rel.terms {
                terms.push(format!("({}, {})", int(*coef), names.get(*i as usize).ok_or("公理的保证里提到了没有的参数")?));
            }
            conds.push(format!("[{}].iter().try_fold({}i128, |s, (c, v)| s.checked_add(*c as i128 * *v as i128)).is_some_and(|s| s <= 0)", terms.join(", "), rel.constant));
        }
        conds.extend(short);
        out += &format!("let r = {}; if !({}) {{ return Err(Refused::Broken); }} r }})", call(&names)?, conds.join(" && "));
        Ok(out)
    }

    fn pat(&self, p: &Pat) -> R<String> {
        let all = |subs: &[Pat], sep: &str| Ok::<_, String>(subs.iter().map(|s| self.pat(s)).collect::<R<Vec<_>>>()?.join(sep));
        Ok(match p {
            Pat::Wild => "_".into(),
            Pat::Bind(id) => match self.p.locals.get(*id as usize) {
                Some(l) if l.mutable => format!("mut {}", self.var(*id)),
                _ => self.var(*id),
            },
            Pat::Int(n) => int(*n),
            Pat::Str(s) => format!("{s:?}"),
            Pat::Bool(b) => b.to_string(),
            Pat::Variant(v, subs) if subs.is_empty() => variant(*v)?.into(),
            Pat::Variant(v, subs) => format!("{}({})", variant(*v)?, all(subs, ", ")?),
            Pat::Tuple(subs) => format!("({})", all(subs, ", ")?),
            Pat::Or(subs) => format!("({})", all(subs, " | ")?),
        })
    }

    fn block(&self, b: &Block, depth: usize) -> R<String> {
        let pad = "    ".repeat(depth + 1);
        let mut out = String::from("{\n");
        for s in &b.stmts {
            out += &format!("{pad}{};\n", self.stmt(s, depth + 1)?);
        }
        if let Some(e) = &b.tail {
            out += &format!("{pad}{}\n", self.expr(e, depth + 1)?);
        }
        Ok(out + &"    ".repeat(depth) + "}")
    }

    fn stmt(&self, s: &Stmt, depth: usize) -> R<String> {
        Ok(match s {
            Stmt::Let { pat, init, else_ } => {
                // 写明类型：`None` 这种值自己看不出类型。
                let note = if init.ty == Ty::Never { String::new() } else { format!(": {}", ty(&init.ty)?) };
                let head = format!("let {}{note} = {}", self.pat(pat)?, self.expr(init, depth)?);
                match else_ {
                    Some(b) => format!("{head} else {}", self.block(b, depth)?),
                    None => head,
                }
            }
            Stmt::Assign { local, value } => format!("{} = {}", self.var(*local), self.expr(value, depth)?),
            Stmt::Expr(e) => self.expr(e, depth)?,
            Stmt::For { pat, iter, body, .. } => {
                let iter = match iter {
                    Iter::Range(lo, hi) => format!("{}..{}", self.expr(lo, depth)?, self.expr(hi, depth)?),
                    Iter::Each(e) => self.expr(e, depth)?,
                };
                format!("for {} in {iter} {}", self.pat(pat)?, self.block(body, depth)?)
            }
        })
    }

    fn expr(&self, e: &Expr, depth: usize) -> R<String> {
        let sub = |e: &Expr| self.expr(e, depth);
        let all = |items: &[Expr]| Ok::<_, String>(items.iter().map(sub).collect::<R<Vec<_>>>()?.join(", "));
        Ok(match &e.kind {
            ExprKind::Int(n) if *n < 0 => format!("({})", int(*n)),
            ExprKind::Int(n) => int(*n),
            ExprKind::Str(s) => format!("{s:?}"),
            ExprKind::Bool(b) => b.to_string(),
            // 别的值在 Rust 里都是抄一份就行的；数组不是，读它的时候写明“抄一份”。
            ExprKind::Local(id) if e.ty.has_array() => format!("{}.clone()", self.var(*id)),
            ExprKind::Local(id) => self.var(*id),
            // 问数组有几个成员、取其中一个，都不用把它抄一份。
            ExprKind::Call(Func::ArrayLen, args) => match args.as_slice() {
                [Expr { kind: ExprKind::Local(id), .. }] => format!("rt::len(&{})", self.var(*id)),
                [other] => format!("rt::len(&{})", sub(other)?),
                _ => return Err("生成的 Rust 里 Array.len 的参数不对".into()),
            },
            // 文字按下标取的是字节。
            ExprKind::Index(id, index) if self.p.locals.get(*id as usize).is_some_and(|l| l.ty == Ty::Str) => format!("rt::byte({}, {})?", self.var(*id), sub(index)?),
            ExprKind::Index(id, index) => format!("rt::at(&{}, {})?", self.var(*id), sub(index)?),
            ExprKind::Array(items) => format!("vec![{}]", all(items)?),
            ExprKind::Call(f, args) => call(*f, &args.iter().map(sub).collect::<R<Vec<_>>>()?)?,
            ExprKind::Invoke(k, args) => match self.p.funcs.get(*k as usize) {
                Some(f) if f.outside.is_some() => self.outside(*k, f, &args.iter().map(sub).collect::<R<Vec<_>>>()?)?,
                _ => format!("{}({})?", self.helper(*k), all(args)?),
            },
            ExprKind::Make(v, args) => {
                let types = match &e.ty {
                    Ty::Option(t) => ty(t)?,
                    Ty::Result(t, e) => format!("{}, {}", ty(t)?, ty(e)?),
                    other => return Err(format!("生成的 Rust 里没有 {other} 这种值")),
                };
                let args = if args.is_empty() { String::new() } else { format!("({})", all(args)?) };
                format!("{}::<{types}>{args}", variant(*v)?)
            }
            ExprKind::Field(inner, _) => return Err(format!("生成的 Rust 里没有 {} 这种值", inner.ty)),
            ExprKind::Unary(UnOp::Not, x) => format!("(!{})", sub(x)?),
            ExprKind::Unary(UnOp::Neg, x) => format!("rt::neg({})?", sub(x)?),
            ExprKind::Binary(op, a, b) => {
                let (a, b) = (sub(a)?, sub(b)?);
                match op {
                    BinOp::Add => format!("rt::add({a}, {b})?"),
                    BinOp::Sub => format!("rt::sub({a}, {b})?"),
                    BinOp::Mul => format!("rt::mul({a}, {b})?"),
                    BinOp::Div => format!("rt::div({a}, {b})?"),
                    BinOp::Rem => format!("rt::rem({a}, {b})?"),
                    BinOp::Or | BinOp::And | BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::BitOr | BinOp::BitAnd => format!("({a} {} {b})", op.symbol()),
                }
            }
            ExprKind::Tuple(items) => format!("({})", all(items)?),
            ExprKind::Block(b) => format!("({})", self.block(b, depth)?),
            ExprKind::If(cond, then, other) => {
                let mut out = format!("(if {} {}", sub(cond)?, self.block(then, depth)?);
                if let Some(other) = other {
                    out += &format!(" else {{ {} }}", sub(other)?);
                }
                out + ")"
            }
            ExprKind::Match(subject, arms) => {
                let pad = "    ".repeat(depth + 1);
                // 花括号让它变成一个复制出来的值：条件里改原来那个变量，不影响正在对的这一个。
                let mut out = format!("(match {{ {} }} {{\n", sub(subject)?);
                for arm in arms {
                    let guard = arm.guard.as_ref().map(|g| self.expr(g, depth + 1).map(|g| format!(" if {g}"))).transpose()?.unwrap_or_default();
                    out += &format!("{pad}{}{guard} => {},\n", self.pat(&arm.pat)?, self.expr(&arm.body, depth + 1)?);
                }
                out + &"    ".repeat(depth) + "})"
            }
            ExprKind::Return(x) => format!("(return Ok({}))", sub(x)?),
            ExprKind::Break => "(break)".into(),
            ExprKind::Continue => "(continue)".into(),
        })
    }
}

fn variant(v: Variant) -> R<&'static str> {
    match v {
        Variant::Some | Variant::None | Variant::Ok | Variant::Err => Ok(v.name()),
        Variant::FsNotFound | Variant::FsDenied | Variant::FsTooBig | Variant::FsNotFile | Variant::FsOther => Err(format!("生成的 Rust 里没有 {}", v.name())),
    }
}

/// 只列得出处理文字的那些。别的到不了这里：几丁核对过探针不调用它们。
fn call(f: Func, args: &[String]) -> R<String> {
    Ok(match (f, args) {
        (Func::StrLines, [t]) => format!("rt::lines({t})"),
        (Func::StrSplit, [t, sep]) => format!("rt::split({t}, {sep})"),
        (Func::SeqNth, [all, n]) => format!("rt::nth({all}, {n})"),
        (Func::SeqCollect, [all, max]) => format!("rt::collect({all}, {max})"),
        (Func::StrTrim, [t]) => format!("{t}.trim()"),
        (Func::StrIsEmpty, [t]) => format!("{t}.is_empty()"),
        (Func::StrLen, [t]) => format!("rt::bytes({t})"),
        (Func::StrSubstr, [t, start, len]) => format!("rt::substr({t}, {start}, {len})"),
        (Func::StrParseInt, [t]) => format!("{t}.parse::<i64>().ok()"),
        (Func::StrStartsWith, [t, p]) => format!("{t}.starts_with({p})"),
        (Func::StrEndsWith, [t, p]) => format!("{t}.ends_with({p})"),
        (Func::StrContains, [t, p]) => format!("{t}.contains({p})"),
        (Func::StrEqIgnoreCase, [t, p]) => format!("{t}.eq_ignore_ascii_case({p})"),
        (Func::StrStripPrefix, [t, p]) => format!("{t}.strip_prefix({p})"),
        (Func::StrSplitOnce, [t, p]) => format!("{t}.split_once({p})"),
        _ => return Err(format!("生成的 Rust 里没有 {}", f.name())),
    })
}
