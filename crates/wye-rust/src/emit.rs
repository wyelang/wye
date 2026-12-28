//! 逐句翻译。每个表达式都自带括号，不去想优先级。

use chitin::Admitted;
use wye_core::ir::{BinOp, Block, Expr, ExprKind, Iter, LocalId, Pat, Program, Stmt, UnOp};
use wye_core::stdlib::{Field, Func, Variant};
use wye_core::ty::{Ty, TypeDef, VariantDef};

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

/// 这个探针在生成的文件里占了哪些名字：它自己的，它定义的各个函数的，和它定义的各个类型的。公理不占：它们在别处。
pub fn names(p: &Program) -> Vec<String> {
    let e = Emit { p, axioms: "", me: None };
    let helpers = (0..).zip(&p.funcs).filter(|(_, f)| f.outside.is_none()).map(|(k, _)| e.helper(k));
    // 调用自己的函数写成两个：从外面调用的那一个，和一层一层往里走的那一个。
    let again = (0..).zip(&p.funcs).filter(|(_, f)| f.recur.is_some()).map(|(k, _)| e.again(k));
    std::iter::once(p.name.clone()).chain(helpers).chain(again).chain(p.types.iter().map(|def| type_name(&p.name, def))).collect()
}

/// 探针自己定义的类型在 Rust 里叫什么：“探针名__类型名”，从模块引入的是“探针名__模块名__类型名”。
/// 名字写不成 Rust 的（程序包里读出来的没有名字），叫“探针名__T编号”。
fn type_name(probe: &str, def: &TypeDef) -> String {
    if def.name().split("::").all(plain) {
        format!("{probe}__{}", def.name().replace("::", "__"))
    } else {
        format!("{probe}__T{}", def.id())
    }
}

/// struct 的各个成员在 Rust 里叫什么：照源程序里的名字。有哪个名字写不成 Rust 的，就全都叫 `f0`、`f1`……
fn members(v: &VariantDef) -> Vec<String> {
    let fine = |name: &String| plain(name) && !name.starts_with(|c: char| c.is_ascii_digit()) && !matches!(name.as_str(), "self" | "super" | "crate" | "Self" | "_");
    if v.names.len() == v.fields.len() && v.names.iter().all(fine) {
        v.names.iter().map(|name| if KEYWORDS.contains(&name.as_str()) { format!("r#{name}") } else { name.clone() }).collect()
    } else {
        (0..v.fields.len()).map(|i| format!("f{i}")).collect()
    }
}

/// enum 的各种情况在 Rust 里叫什么：照源程序里的名字。有哪个名字写不成 Rust 的，就全都叫 `V0`、`V1`……
fn cases(def: &TypeDef) -> Vec<String> {
    let fine = |name: &str| plain(name) && name.starts_with(|c: char| c.is_ascii_uppercase()) && name != "Self";
    if def.variants().iter().all(|v| fine(&v.name)) {
        def.variants().iter().map(|v| v.name.clone()).collect()
    } else {
        (0..def.variants().len()).map(|k| format!("V{k}")).collect()
    }
}

/// 是不是写成 Rust 的 struct：源程序里写成 struct 的。别的（enum，哪怕只有一种情况）写成 Rust 的 enum。
fn is_struct(def: &TypeDef) -> bool {
    def.record() && def.only().is_some()
}

/// 探针自己定义的类型，各写成一个公开的 Rust 类型：探针的结果里可能有它们。
/// 成员都是数据（数字、布尔、借来的文字，和由它们拼成的），所以都能照抄（`Copy`）。
fn types(p: &Program) -> R<String> {
    let mut out = String::new();
    for def in &p.types {
        let name = type_name(&p.name, def);
        let life = if Ty::Def(def.clone()).has_text() { "<'a>" } else { "" };
        out += &format!("\n/// 探针 {} 自己定义的类型 {}。\n#[derive(Clone, Copy, Debug, PartialEq, Eq)]\n", comment(&p.name), comment(def.name()));
        match def.only().filter(|_| is_struct(def)) {
            Some(v) => {
                out += &format!("pub struct {name}{life} {{\n");
                for (member, field) in members(v).iter().zip(&v.fields) {
                    out += &format!("    pub {member}: {},\n", ty(field, &p.name)?);
                }
            }
            None => {
                out += &format!("pub enum {name}{life} {{\n");
                for (case, v) in cases(def).iter().zip(def.variants()) {
                    let fields = v.fields.iter().map(|f| ty(f, &p.name)).collect::<R<Vec<_>>>()?;
                    out += &if fields.is_empty() { format!("    {case},\n") } else { format!("    {case}({}),\n", fields.join(", ")) };
                }
            }
        }
        out += "}\n";
    }
    Ok(out)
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
            let written = ty(&local.ty, &p.name)?;
            params.push(format!("{name}: {}", if hands_text { written } else { written.replace("&'a str", "&str") }));
        }
        let (generics, ret) = match (hands_text, takes_text) {
            (true, true) => ("<'a>", ty(&f.ret, &p.name)?),
            (true, false) => ("", ty(&f.ret, &p.name)?.replace("&'a str", "&'static str")),
            (false, _) => ("", ty(&f.ret, &p.name)?),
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
    let e = Emit { p, axioms, me: None };
    let (name, ret) = (function(&p.name)?, ty(&p.ret, &p.name)?);
    let mut params: Vec<String> = (0..).take(p.params.len()).map(|i| format!("{}: &'a str", e.var(i))).collect();
    // 外面给的、往里写的缓冲区（S26）：一进来先清空，不管里面原来有什么。
    let mut cleared = String::new();
    for id in p.out_ids() {
        let local = p.locals.get(id as usize).ok_or("外面给的缓冲区不在变量表里")?;
        params.push(format!("{}: &mut {}", e.var(id), ty(&local.ty, &p.name)?));
        cleared += &format!("    {}.clear();\n", e.var(id));
    }
    let mut out = format!("/// 来自 {}。最坏 {} 步（契约给了 {}）。\n", comment(file), admitted.steps(), p.contract.steps.map_or(0, |l| l.value));
    // 用了公理的探针：写明信了什么。它们的步数是照程序里写的数记的，结果每次都照契约再看一眼。
    for axiom in wye_core::outside::written(p) {
        out += &format!("///\n/// 信着的、没有核对的外面的代码（在 `{axioms}` 里）：{}\n", comment(&axiom.line()));
    }
    if p.outs != 0 {
        out += "///\n/// 往外交的东西写在后面那几个缓冲区里，进来的时候先清空。没有结果（`Err`）的时候，里面的东西不作数。\n";
    }
    out += &format!("pub fn {name}<'a>({}) -> Result<{ret}, Refused> {{\n{cleared}", params.join(", "));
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
            // 借来的缓冲区：东西在调用的一方那里。
            let lent = if local.is_buffer() { "&mut " } else { "" };
            params.push(format!("{}: {lent}{}", e.var(id), ty(&local.ty, &p.name)?));
        }
        let ret = ty(&f.ret, &p.name)?;
        let Some(recur) = &f.recur else {
            out += &format!("\nfn {}<'a>({}) -> Result<{ret}, Refused> {{\n    Ok({})\n}}\n", e.helper(k), params.join(", "), e.block(&f.body, 1)?);
            continue;
        };
        // 调用自己的函数（S25）写成两个。外面调用的是头一个：它把次数给足，说深度最多到哪里。
        // 一层一层往里走的是第二个，多带两样：这一层的深度得比 `above` 小（外面进来的是写明的上限加一，
        // 自己调用自己的是调用那一层的深度）、不比下限小——几丁核对过，这里再比一遍，栈就是照这个层数算的；
        // `calls` 是函数体还能再跑几遍，用完了不跑，交出写明的那个值。
        let (lo, hi) = f.depths().ok_or("调用自己的函数没有写明深度的范围")?;
        let depth = start.checked_add(recur.depth).filter(|_| recur.depth < f.params).ok_or("调用自己的函数没有深度这个参数")?;
        let inner = Emit { p, axioms, me: Some((k, depth)) };
        let names: Vec<String> = (start..start.saturating_add(f.params)).map(|id| e.var(id)).collect();
        out += &format!("\nfn {}<'a>({}) -> Result<{ret}, Refused> {{\n    let mut calls = {}u64;\n    {}({}, {}, &mut calls)\n}}\n", e.helper(k), params.join(", "), recur.calls, e.again(k), names.join(", "), int(hi.saturating_add(1)));
        out += &format!(
            "\nfn {}<'a>({}, above: i64, calls: &mut u64) -> Result<{ret}, Refused> {{\n    if {depth} < {} || {depth} >= above {{\n        return Err(Refused::Broken);\n    }}\n    if *calls == 0 {{\n        return Ok({});\n    }}\n    *calls -= 1;\n    Ok({})\n}}\n",
            e.again(k),
            params.join(", "),
            int(lo),
            inner.expr(&recur.otherwise, 2)?,
            inner.block(&f.body, 1)?,
            depth = e.var(depth),
        );
    }
    out += &types(p)?;
    Ok(out)
}

/// `probe` 是探针的名字：自己定义的类型，名字前面带着它。
fn ty(t: &Ty, probe: &str) -> R<String> {
    let ty = |t: &Ty| ty(t, probe);
    Ok(match t {
        Ty::Int => "i64".into(),
        Ty::Bool => "bool".into(),
        Ty::Str => "&'a str".into(),
        Ty::Unit => "()".into(),
        Ty::Option(t) => format!("Option<{}>", ty(t)?),
        Ty::Result(t, e) => format!("Result<{}, {}>", ty(t)?, ty(e)?),
        Ty::Tuple(items) => format!("({})", items.iter().map(&ty).collect::<R<Vec<_>>>()?.join(", ")),
        Ty::Array(item, _) if **item == Ty::Byte => "Vec<u8>".into(),
        Ty::Array(item, _) => format!("Vec<{}>", ty(item)?),
        Ty::Def(def) => format!("{}{}", type_name(probe, def), if t.has_text() { "<'a>" } else { "" }),
        // 探针里的一串值只可能是从文字里切出来的。
        Ty::Seq(item) if **item == Ty::Str => "rt::Pieces<'a>".into(),
        Ty::Never | Ty::Finding | Ty::Outcome | Ty::Change | Ty::FsError | Ty::Listener | Ty::Proc | Ty::Byte | Ty::Seq(_) | Ty::Param(_) => return Err(format!("生成的 Rust 里没有 {t} 这种值")),
    })
}

/// 往成员是字节的缓冲区里放：几丁核对过 `v` 在 0 到 255 里，这里换成一个字节的时候再看一眼。别的成员什么都不用做。
fn one_byte(item: &Ty) -> &'static str {
    if *item == Ty::Byte { "let Ok(v) = u8::try_from(v) else { return Err(Refused::Broken) }; " } else { "" }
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
    /// 现在写的是哪个调用自己的函数的函数体，和它的深度是哪个变量。别的地方是 `None`。
    me: Option<(u32, LocalId)>,
}

impl Emit<'_> {
    fn ty(&self, t: &Ty) -> R<String> {
        ty(t, &self.p.name)
    }

    /// 自己定义的类型的一个值，或者对着它的一个模式（两样在 Rust 里写出来一样）：`parts` 是各个成员。
    fn shaped(&self, def: &TypeDef, k: u32, parts: &[String]) -> R<String> {
        let v = def.variants().get(k as usize).filter(|v| v.fields.len() == parts.len()).ok_or("自己定义的类型里没有这种情况")?;
        let name = type_name(&self.p.name, def);
        if is_struct(def) {
            let fields: Vec<String> = members(v).iter().zip(parts).map(|(member, part)| format!("{member}: {part}")).collect();
            return Ok(format!("{name} {{ {} }}", fields.join(", ")));
        }
        let case = cases(def).swap_remove(k as usize);
        Ok(if parts.is_empty() { format!("{name}::{case}") } else { format!("{name}::{case}({})", parts.join(", ")) })
    }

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

    /// 调用自己的第 `k` 个函数，一层一层往里走的那一个叫什么。
    fn again(&self, k: u32) -> String {
        format!("{}__again", self.helper(k))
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

    /// `ty` 是这个模式对着的值的类型：自己定义的类型，模式里写的是第几种情况，叫什么要看定义。
    fn pat(&self, p: &Pat, ty: &Ty) -> R<String> {
        let each = |subs: &[Pat], tys: &[Ty]| match subs.len() == tys.len() {
            true => subs.iter().zip(tys).map(|(s, t)| self.pat(s, t)).collect::<R<Vec<_>>>(),
            false => Err("模式的成员个数和类型对不上".to_string()),
        };
        Ok(match p {
            Pat::Wild => "_".into(),
            Pat::Bind(id) => match self.p.locals.get(*id as usize) {
                Some(l) if l.mutable => format!("mut {}", self.var(*id)),
                _ => self.var(*id),
            },
            Pat::Int(n) => int(*n),
            Pat::Str(s) => format!("{s:?}"),
            Pat::Bool(b) => b.to_string(),
            Pat::Variant(Variant::Of(k), subs) => match ty {
                Ty::Def(def) => self.shaped(def, *k, &each(subs, &Variant::Of(*k).fields(ty).unwrap_or_default())?)?,
                other => return Err(format!("模式对着的 {other} 不是自己定义的类型")),
            },
            Pat::Variant(v, subs) if subs.is_empty() => variant(*v)?.into(),
            Pat::Variant(v, subs) => format!("{}({})", variant(*v)?, each(subs, &v.fields(ty).ok_or("模式和类型对不上")?)?.join(", ")),
            Pat::Tuple(subs) => match ty {
                Ty::Tuple(items) => format!("({})", each(subs, items)?.join(", ")),
                _ => format!("({})", each(subs, &[])?.join(", ")),
            },
            Pat::Or(subs) => format!("({})", subs.iter().map(|s| self.pat(s, ty)).collect::<R<Vec<_>>>()?.join(" | ")),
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
                let note = if init.ty == Ty::Never { String::new() } else { format!(": {}", self.ty(&init.ty)?) };
                let head = format!("let {}{note} = {}", self.pat(pat, &init.ty)?, self.expr(init, depth)?);
                match else_ {
                    Some(b) => format!("{head} else {}", self.block(b, depth)?),
                    None => head,
                }
            }
            Stmt::Assign { local, value } => format!("{} = {}", self.var(*local), self.expr(value, depth)?),
            // 缓冲区（一个可变的 `Vec`）。要加的值先算好放进一个名字里：它里面可能正读着这个缓冲区。
            // 几丁核对过这时候还没满；这里照它最多放几个再比一遍，万一核对错了，也只是没有结果，不会越长越大。
            Stmt::Push { local, value } => {
                let (item, max) = self.p.buffer(*local).ok_or("往不是缓冲区的东西里加")?;
                let all = self.var(*local);
                format!("{{ let v = {}; {}if {all}.len() >= {max}usize {{ return Err(Refused::Broken); }} {all}.push(v) }}", self.expr(value, depth)?, one_byte(item))
            }
            // 改的只能是已经放进去的成员：下标先算、值后算，和解释器一个先后。
            Stmt::Put { local, index, value } => {
                let (item, _) = self.p.buffer(*local).ok_or("改的不是缓冲区的成员")?;
                let all = self.var(*local);
                format!(
                    "{{ let i = {}; let v = {}; {}match usize::try_from(i).ok().and_then(|i| {all}.get_mut(i)) {{ Some(slot) => *slot = v, None => return Err(Refused::Broken) }} }}",
                    self.expr(index, depth)?,
                    self.expr(value, depth)?,
                    one_byte(item)
                )
            }
            Stmt::Expr(e) => self.expr(e, depth)?,
            Stmt::For { pat, iter, body, .. } => {
                let (iter, item) = match iter {
                    Iter::Range(lo, hi) => (format!("{}..{}", self.expr(lo, depth)?, self.expr(hi, depth)?), &Ty::Int),
                    Iter::Each(e) => match &e.ty {
                        Ty::Seq(item) | Ty::Array(item, _) => (self.expr(e, depth)?, &**item),
                        other => return Err(format!("生成的 Rust 里不能遍历 {other}")),
                    },
                };
                format!("for {} in {iter} {}", self.pat(pat, item)?, self.block(body, depth)?)
            }
        })
    }

    /// 算 `e` 的时候会不会动缓冲区 `id`。
    fn touches(&self, e: &Expr, id: LocalId) -> bool {
        let mut touched = false;
        wye_core::walk::assigned(e, &mut |other| touched |= other == id);
        touched
    }

    /// 借缓冲区给第 `k` 个函数的一次调用。别的参数先按先后算好，各放进一个名字里：它们里面可能正读着、
    /// 或者又借着同一个缓冲区，而借出去的那一下得在最后。
    fn lending(&self, k: u32, args: &[Expr], depth: usize) -> R<String> {
        let (mut first, mut names) = (String::new(), Vec::new());
        for (i, a) in args.iter().enumerate() {
            match &a.kind {
                ExprKind::Lend(id) => {
                    // 自己也是借来的：再借出去一层，不是把它交掉。
                    let starts = self.p.starts().unwrap_or_default();
                    let mine = self.p.out_ids().contains(id) || self.p.funcs.iter().zip(starts).any(|(f, start)| (start..start.saturating_add(f.params)).contains(id));
                    names.push(format!("&mut {}{}", if mine { "*" } else { "" }, self.var(*id)));
                }
                _ => {
                    first += &format!("let a{i}: {} = {}; ", self.ty(&a.ty)?, self.expr(a, depth)?);
                    names.push(format!("a{i}"));
                }
            }
        }
        let call = match (self.p.funcs.get(k as usize), self.me) {
            (Some(f), _) if f.outside.is_some() => return Err("公理收不了缓冲区".into()),
            (Some(_), Some((me, depth))) if me == k => format!("{}({}, {}, calls)?", self.again(k), names.join(", "), self.var(depth)),
            (Some(_), me) if me.is_none_or(|(me, _)| k < me) => format!("{}({})?", self.helper(k), names.join(", ")),
            _ => return Err("生成的 Rust 里这个函数不能这样调用".into()),
        };
        Ok(format!("{{ {first}{call} }}"))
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
            // 成员是字节的，取出来是一个数。
            ExprKind::Index(id, index) if self.p.buffer(*id).is_some_and(|(item, _)| *item == Ty::Byte) => format!("{{ let i = {}; i64::from(rt::at(&{}, i)?) }}", sub(index)?, self.var(*id)),
            // 算下标的时候会动这个缓冲区（借给了别人、往里加了）：先把下标算好，再去读它。
            ExprKind::Index(id, index) if self.touches(index, *id) => format!("{{ let i = {}; rt::at(&{}, i)? }}", sub(index)?, self.var(*id)),
            ExprKind::Index(id, index) => format!("rt::at(&{}, {})?", self.var(*id), sub(index)?),
            ExprKind::Array(items) => format!("vec![{}]", all(items)?),
            ExprKind::Lend(_) => return Err("生成的 Rust 里缓冲区只能借给一次函数调用".into()),
            ExprKind::Invoke(k, args) if args.iter().any(|a| matches!(a.kind, ExprKind::Lend(_))) => self.lending(*k, args, depth)?,
            ExprKind::Call(f, args) => call(*f, &args.iter().map(sub).collect::<R<Vec<_>>>()?)?,
            ExprKind::Invoke(k, args) => match self.p.funcs.get(*k as usize) {
                Some(f) if f.outside.is_some() => self.outside(*k, f, &args.iter().map(sub).collect::<R<Vec<_>>>()?)?,
                // 函数调用它自己：带上这一层的深度和剩下的次数。
                Some(_) if self.me.is_some_and(|(me, _)| me == *k) => match self.me {
                    Some((_, depth)) => format!("{}({}, {}, calls)?", self.again(*k), all(args)?, self.var(depth)),
                    None => return Err("生成的 Rust 里这个函数不能调用自己".into()),
                },
                Some(_) if self.me.is_none_or(|(me, _)| *k < me) => format!("{}({})?", self.helper(*k), all(args)?),
                _ => return Err("生成的 Rust 里这个函数不能这样调用".into()),
            },
            // 自己定义的类型。struct 的值外面套一层括号：Rust 在 if、match 后面不许直接写花括号的值。
            ExprKind::Make(Variant::Of(k), args) => match &e.ty {
                Ty::Def(def) => format!("({})", self.shaped(def, *k, &args.iter().map(sub).collect::<R<Vec<_>>>()?)?),
                other => return Err(format!("生成的 Rust 里没有 {other} 这种值")),
            },
            ExprKind::Make(v, args) => {
                let types = match &e.ty {
                    Ty::Option(t) => self.ty(t)?,
                    Ty::Result(t, e) => format!("{}, {}", self.ty(t)?, self.ty(e)?),
                    other => return Err(format!("生成的 Rust 里没有 {other} 这种值")),
                };
                let args = if args.is_empty() { String::new() } else { format!("({})", all(args)?) };
                format!("{}::<{types}>{args}", variant(*v)?)
            }
            // struct 的成员照名字取。只有一种情况的 enum（源程序里写不出这样取，程序包里可以有）拆开来取。
            ExprKind::Field(inner, Field::Part(i)) => match &inner.ty {
                Ty::Def(def) => match def.only().filter(|v| (*i as usize) < v.fields.len()) {
                    Some(v) if is_struct(def) => format!("{}.{}", sub(inner)?, members(v).swap_remove(*i as usize)),
                    Some(v) => {
                        let parts: Vec<String> = (0..v.fields.len()).map(|j| if j == *i as usize { "part".to_string() } else { "_".to_string() }).collect();
                        format!("(match {{ {} }} {{ {} => part }})", sub(inner)?, self.shaped(def, 0, &parts)?)
                    }
                    None => return Err(format!("{} 的成员不能这样取", inner.ty)),
                },
                other => return Err(format!("生成的 Rust 里没有 {other} 这种值")),
            },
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
                    out += &format!("{pad}{}{guard} => {},\n", self.pat(&arm.pat, &subject.ty)?, self.expr(&arm.body, depth + 1)?);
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
        Variant::FsNotFound | Variant::FsDenied | Variant::FsTooBig | Variant::FsNotFile | Variant::FsOther | Variant::Of(_) => Err(format!("生成的 Rust 里没有 {}", v.name())),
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
