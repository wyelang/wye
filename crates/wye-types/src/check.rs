//! 类型检查：一边查，一边把语法树变成核心表示。
//!
//! 没有类型推导的“未知数”：每个表达式的类型都能从它自己和它的上下文直接得出。
//! 得不出来的（比如单独一个 `None`）就报错，要求写明。这样几丁核对时也不用推导。
//!
//! 遇到第一个错就停。报错是写给模型看的，尽量说清楚该怎么改。

use std::cell::Cell;
use std::sync::Arc;

use wye_core::cost::MAX_PARAMS;
use wye_core::expand;
use wye_core::ir::{self, At, LocalId};
use wye_core::rules::{self, MAX_ARRAY, MAX_AXIOMS, MAX_AXIOM_STEPS, MAX_BUFFER, MAX_FUNCS, MAX_OUTS, MAX_RECUR_DEPTH, MAX_RELS};
use wye_core::stdlib::{self, Field, Func, Variant};
use wye_core::ty::{DefError, Ty, TypeDef, VariantDef, MAX_FIELDS, MAX_TUPLE, MAX_TYPES, MAX_TY_DEPTH, MAX_TY_NODES, MAX_VARIANTS};
use wye_core::walk;
use wye_syntax::ast::{self, AssignOp, BinOp, ClauseKind, ExprKind, PatKind, StmtKind, TypeKind, UnOp};
use wye_syntax::{Diag, Span};

use crate::exhaust;
use crate::once;

type R<T> = Result<T, Diag>;

fn too_big(span: Span) -> Diag {
    Diag::new(span, format!("这个值的类型太大了：一个类型最多由 {MAX_TY_NODES} 个部分组成、最多套 {MAX_TY_DEPTH} 层")).hint("不要把元组一层层地包进元组里；把要用的那几个值单独取出来")
}

/// 程序能调用的全部函数，报错时列给模型看。
/// 报错里列出来的“能调用的函数”。从标准库表里念出来，不手写：手写的那一份在加 `fs::read_dir` 的时候漏掉过。
fn callable() -> String {
    format!("能调用的只有：{}", stdlib::functions().join("、"))
}
const TYPES: &str = "类型有：Int、Bool、Str、Option<T>、Result<T, E>、Seq<T>、Finding、FsError、Listener、Proc，元组，和数组 [T; max N]。自己的类型要先定义，写在最外层：struct 名字 { 成员: 类型 } 或 enum 名字 { 变体, 变体(类型) }";

/// 自己定义的类型不能叫这些名字：自带的类型，和不带类型名就能写的那几个变体。
const RESERVED_TYPES: [&str; 17] = ["Int", "Bool", "Str", "Byte", "Option", "Result", "Seq", "Finding", "Outcome", "Change", "FsError", "Listener", "Proc", "Some", "None", "Ok", "Err"];

/// 类型为什么不能自己套自己。
const NO_SELF: &str = "一个类型占多大，写下来的时候就得定得了：它里面不能有它自己，隔着 Option、元组或者别的类型也不行。要放一串同样的东西，用数组（放在变量里：let words: [Token; max 64] = …），或者边走边算、不存下来";

/// 修复的结论怎么写。
const OUTCOMES: &str = "修复的结论用 Outcome::done(回执, \"说明\")（改了，留下）、Outcome::reverted(回执, \"说明\")（没改成，改回去）、Outcome::nothing(\"说明\")（不用改）或 Outcome::failed(\"说明\")（没改成，什么都没动）来写";

/// 要恰好用一次的值，报错里怎么称呼。
fn once_name(ty: &Ty) -> &'static str {
    if once::holds_receipt(ty) {
        "回执"
    } else {
        "结论"
    }
}

/// 数组的成员只能是什么。
const ITEMS: &str = "数组的成员只能是数据：Int、Bool、Str，和由它们拼成的 Option、Result、元组、自己定义的类型";

/// 缓冲区怎么声明。
const BUFFER_SHAPE: &str = "缓冲区写成 let mut xs: [Int; max 64] = [];：类型要写明，一开始是空的，再用 xs.push(值); 一个一个往里加";

/// 缓冲区能做什么。
const BUFFER_USES: &str = "缓冲区能做的只有四样：xs.push(值);（往后加一个）、xs[i] = 值;（改一个）、xs[i]（取一个）、xs.len()（现在有几个）";

/// 缓冲区怎么借给函数。
const LEND_SHAPE: &str = "函数头上写 nodes: &mut [Int; max 64]，调用的地方写 add(&mut nodes, …)；两边的成员类型和 max 要一样";

/// 函数的这个参数是不是借来的缓冲区。数组传不进函数，所以参数的类型是它的，一定是借来的。
fn lent(ty: &Ty) -> bool {
    matches!(ty, Ty::Array(..))
}

/// 参数的类型写出来给人看。
fn param_ty(ty: &Ty) -> String {
    if lent(ty) {
        format!("&mut {ty}")
    } else {
        ty.to_string()
    }
}

/// 缓冲区写在了检查或者修复里。
fn probes_only(span: Span) -> Diag {
    Diag::new(span, "缓冲区只能用在探针里").hint("检查和修复是装进程序包、交给别的机器去跑的，缓冲区还装不进程序包。要存一组值，用数组：….collect(max: N)，最多 256 个，造出来就不变")
}

/// 调用自己的函数怎么写。
const RECUR_SHAPE: &str = "会调用自己的函数要在函数头上写明两样：decreases depth（depth 是一个 Int 参数，requires 里写着它的范围，每一处调用自己都给它 depth - 1）和 calls 4096 else None（从外面调用一次，函数体最多走 4096 遍；走完了再调用，交出的就是 else 后面那个写死的值）";

/// 调用自己的函数写在了检查或者修复里。
fn recursion_probes_only(span: Span) -> Diag {
    Diag::new(span, "调用自己的函数只能用在探针里").hint("检查和修复是装进程序包、交给别的机器去跑的，调用自己的函数还装不进程序包。改成 for 循环，圈数写明上界")
}

/// `calls N else 值` 里的值只能是写死的：数字、布尔、文字，和拿它们拼成的变体、元组、struct 的值。
fn fixed(e: &ast::Expr) -> R<()> {
    let ok = match &e.kind {
        ExprKind::Int(_) | ExprKind::Str(_) | ExprKind::Bool(_) => true,
        ExprKind::Unary { op: UnOp::Neg, expr } => matches!(expr.kind, ExprKind::Int(_)),
        ExprKind::Path(segs) => segs.last().is_some_and(|s| upper(&s.name)),
        ExprKind::Call { callee, args } if callee.last().is_some_and(|s| upper(&s.name)) => return args.iter().try_for_each(|a| fixed(&a.value)),
        ExprKind::Tuple(items) => return items.iter().try_for_each(fixed),
        ExprKind::Record { fields, .. } => return fields.iter().try_for_each(|f| fixed(&f.value)),
        _ => false,
    };
    if ok {
        return Ok(());
    }
    Err(Diag::new(e.span, "calls … else 后面只能是一个写死的值").hint("次数用完的时候函数体没有在跑，参数和变量都不在手上，所以这里不能有名字、运算和调用。能写的是数字、true / false、引号里的文字，和拿它们拼成的 None、Some(0)、Err(ParseError::TooLong)、(0, 0)、Token { kind: 0 } 这样的值"))
}

/// 函数头上的 `decreases 参数`、`calls N else 值`：深度是第几个参数，最多走几遍。没有写就是 `None`。
///
/// 深度那个参数得是 `Int`，`requires` 里写着它的范围，从不小于 0 的数到不超过 [`MAX_RECUR_DEPTH`] 的数：
/// 同一时刻最多有几层在跑，就是这个范围里有几个数。
fn recursion(f: &ast::FnDef, params: &[(String, Ty)], contract: Option<&ir::FnContract>) -> R<Option<(u32, u64)>> {
    let (Some(name), Some(calls)) = (&f.decreases, &f.calls) else { return Ok(None) };
    if let Some(g) = f.generics.first() {
        return Err(Diag::new(g.name.span, "泛型函数不能调用自己").hint("去掉类型参数，把要用的那一种类型直接写出来。泛型函数是照着用到的类型各出一份的，它调用自己的时候要是换了一种类型，就一份一份出不完"));
    }
    let Some(i) = params.iter().position(|(n, _)| *n == name.name) else {
        return Err(Diag::new(name.span, format!("decreases 后面的 `{}` 不是这个函数的参数", name.name)).hint(RECUR_SHAPE));
    };
    if params[i].1 != Ty::Int {
        return Err(Diag::new(name.span, format!("decreases 后面要是一个 Int 参数，`{}` 是 {}", name.name, params[i].1)).hint(RECUR_SHAPE));
    }
    match contract.and_then(|c| c.needs.get(i)) {
        Some(ir::Need::Within(lo, hi)) if *lo >= 0 && *hi <= MAX_RECUR_DEPTH => Ok(Some((i as u32, calls.value))),
        // 只写了一头的：另一头是 Int 能装下的最大、最小的数，印出来没有人看得懂。
        Some(ir::Need::Within(lo, hi)) if *lo == i64::MIN || *hi == i64::MAX => {
            let missing = if *hi == i64::MAX { "最大多少" } else { "最小多少" };
            Err(Diag::new(name.span, format!("深度 `{}` 的范围只写了一头，没有写{missing}", name.name)).hint(format!("在 requires 里把两头都写明：requires {0} >= 0 && {0} <= {MAX_RECUR_DEPTH}。最多套几层就是从这个范围来的", name.name)))
        }
        Some(ir::Need::Within(lo, hi)) => Err(Diag::new(name.span, format!("深度 `{}` 的范围要在 0 到 {MAX_RECUR_DEPTH} 之间，requires 里写的是 {lo} 到 {hi}", name.name)).hint(format!(
            "同一时刻最多有几层在跑，就是这个范围里有几个数；执行的一方是照它留栈的，所以不能大。写成 requires {0} >= 0 && {0} <= {MAX_RECUR_DEPTH}",
            name.name
        ))),
        _ => Err(Diag::new(name.span, format!("深度 `{}` 的范围没有写", name.name)).hint(format!("在 requires 里写明它最小多少、最大多少：requires {0} >= 0 && {0} <= {MAX_RECUR_DEPTH}。最多套几层就是从这个范围来的", name.name))),
    }
}

/// 泛型函数照着用到的类型各出一份。所有泛型函数加起来最多出这么多份。
pub const MAX_INSTANCES: usize = 256;

/// 类型是类型参数的值能做什么。
const OPAQUE: &str = "类型参数代表哪一种数据，要到调用的地方才知道。这样的值只能原样传来传去：用变量接住、交出去、放进 Option 或元组里；不能运算、不能调用方法，也拆不开。只有类型参数上写了约束 `: Eq` 的，可以用 == 和 != 比";

/// 想比一个没有写约束的类型参数的值。
const NOT_EQ: &str = "类型参数代表哪一种数据，要到调用的地方才知道，所以不一定比得了。要比它，在类型参数上写约束：fn 名字<T: Eq>(…)。写了以后，调用的地方给的只能是 Int、Str 或 Bool";

/// 写了 `Eq` 的类型参数收什么。
const EQ_TYPES: &str = "写了 Eq 的类型参数只收能用 == 比的那几种：Int、Str、Bool。Option、元组这些先拆开，把里面的值传进去";

/// 同 `Ty::is_data`，只是把类型参数也算作数据：查泛型函数的定义时，`T` 代表的就是“某一种数据”。
fn data(t: &Ty) -> bool {
    match t {
        Ty::Param(_) => true,
        Ty::Option(t) => data(t),
        Ty::Result(t, e) => data(t) && data(e),
        Ty::Tuple(items) => items.iter().all(data),
        other => other.is_data(),
    }
}

/// 类型里有没有提到这个类型参数。
fn mentions(t: &Ty, letter: u8) -> bool {
    match t {
        Ty::Param(c) => *c == letter,
        Ty::Option(t) | Ty::Seq(t) | Ty::Array(t, _) => mentions(t, letter),
        Ty::Result(t, e) => mentions(t, letter) || mentions(e, letter),
        Ty::Tuple(items) => items.iter().any(|i| mentions(i, letter)),
        _ => false,
    }
}

/// 把类型里的类型参数（`letters` 里的第几个）换成 `bound` 里同一个位置上的类型。有哪个还没定下来，就没有结果。
/// 只换一遍：换进来的类型里就算也有类型参数（调用的一方自己的），不再动它。
fn subst(t: &Ty, letters: &[u8], bound: &[Option<Ty>]) -> Option<Ty> {
    Some(match t {
        Ty::Param(c) => bound.get(letters.iter().position(|l| l == c)?)?.clone()?,
        Ty::Option(t) => Ty::option(subst(t, letters, bound)?),
        Ty::Seq(t) => Ty::seq(subst(t, letters, bound)?),
        Ty::Array(t, max) => Ty::array(subst(t, letters, bound)?, *max),
        Ty::Result(t, e) => Ty::result(subst(t, letters, bound)?, subst(e, letters, bound)?),
        Ty::Tuple(items) => Ty::Tuple(items.iter().map(|i| subst(i, letters, bound)).collect::<Option<_>>()?),
        other => other.clone(),
    })
}

/// 照着实际给的值的类型，把参数类型里还没定的类型参数定下来。
/// 只朝一个方向：从给的值看出类型参数，不反过来猜。对不上的地方这里不管，后面比类型的时候会报。
fn bind(want: &Ty, got: &Ty, letters: &[u8], bound: &mut [Option<Ty>]) {
    match (want, got) {
        (Ty::Param(c), _) => {
            if let Some(slot) = letters.iter().position(|l| l == c).and_then(|i| bound.get_mut(i)) {
                slot.get_or_insert_with(|| got.clone());
            }
        }
        (Ty::Option(w), Ty::Option(g)) => bind(w, g, letters, bound),
        (Ty::Result(w, we), Ty::Result(g, ge)) => {
            bind(w, g, letters, bound);
            bind(we, ge, letters, bound);
        }
        (Ty::Tuple(w), Ty::Tuple(g)) if w.len() == g.len() => w.iter().zip(g).for_each(|(w, g)| bind(w, g, letters, bound)),
        _ => {}
    }
}

/// 类型检查，没有模块可用：程序里写了 `use` 就报错。在自己开的栈上跑（见 `wye_syntax::stack`），调用方的栈有多大都不会崩。
pub fn check(file: &ast::File) -> R<ir::Program> {
    wye_syntax::stack::on_own_stack(|| check_on_this_stack(file))
}

/// 就在当前线程的栈上检查。只有确定栈够大时才直接用它。
pub fn check_on_this_stack(file: &ast::File) -> R<ir::Program> {
    program(file, &[], false)
}

/// 类型检查，`modules` 是读进来的模块（`wye_syntax::modules::load` 给的）。
/// 程序用到的函数接进核心表示里；没用到的不带。模块里的函数不管用没用到，都要查得过。
pub fn check_with(file: &ast::File, modules: &[ast::Module]) -> R<ir::Program> {
    wye_syntax::stack::on_own_stack(|| check_with_on_this_stack(file, modules))
}

pub fn check_with_on_this_stack(file: &ast::File, modules: &[ast::Module]) -> R<ir::Program> {
    program(file, modules, true)
}

/// 单独查一个模块：它的每个函数类型都对、不绕圈调用、引入的都找得到也都用到了。`others` 是它引入的模块。
/// 给出它的函数（被调用的排在前面）。步数不在这里算：函数花多少步，要看调用它的地方给了什么。
pub fn check_module(module: &ast::Module, others: &[ast::Module]) -> R<Vec<ir::Function>> {
    wye_syntax::stack::on_own_stack(|| check_module_on_this_stack(module, others))
}

pub fn check_module_on_this_stack(module: &ast::Module, others: &[ast::Module]) -> R<Vec<ir::Function>> {
    module_program_on_this_stack(module, others).map(|shell| shell.funcs)
}

/// 同 [`check_module`]，给出的是一个没有程序体的空壳：函数和它们的变量表都在里面。
/// 带契约的函数可以拿它单独核对（`wye_bounds::functions`）；它不是一项检查，打不成包。
pub fn module_program(module: &ast::Module, others: &[ast::Module]) -> R<ir::Program> {
    wye_syntax::stack::on_own_stack(|| module_program_on_this_stack(module, others))
}

pub fn module_program_on_this_stack(module: &ast::Module, others: &[ast::Module]) -> R<ir::Program> {
    // 它引入的模块又引入了它自己的话，读进来的那一份不要：就是眼前这一个。
    let mut files = vec![Source { module: Some(&module.name), uses: &module.uses, types: &module.types, funcs: &module.funcs }];
    files.extend(others.iter().filter(|m| m.name != module.name).map(|m| Source { module: Some(&m.name), uses: &m.uses, types: &m.types, funcs: &m.funcs }));
    let (mut cx, first) = prepare(&files, None, true)?;
    let mut units = helpers(&mut cx, &files, &first)?;
    for (j, f) in module.funcs.iter().enumerate() {
        units[j] = Some(cx.function(f, j)?);
    }
    cx.unused_imports()?;
    acyclic(&units, &cx.sigs)?;
    instances(&mut cx, &mut units)?;
    // 这个模块自己的泛型函数，模块里没有谁用到的：照着 Int 出一份，后面几层才看得到它的函数体。
    for j in 0..module.funcs.len() {
        if !cx.sigs[j].generics.is_empty() && !cx.sigs.iter().any(|s| s.of.as_ref().is_some_and(|(def, _)| *def == j)) {
            let ints = vec![Ty::Int; cx.sigs[j].generics.len()];
            cx.instance(j, ints, cx.sigs[j].span)?;
        }
    }
    instances(&mut cx, &mut units)?;
    // 没有程序体：一个空壳，只为了把函数照平常的办法排好、量一遍大小。
    let shell = ir::Program { name: module.name.clone(), at: At::default(), params: Vec::new(), outs: 0, ret: Ty::Finding, contract: ir::Contract::default(), types: Vec::new(), locals: Vec::new(), funcs: Vec::new(), body: ir::Block { stmts: Vec::new(), tail: None, ty: Ty::Unit }, proofs: Vec::new(), moving: false, invariants: Vec::new() };
    link(shell, units.into_iter().flatten().collect(), Vec::new(), &cx.sigs, module.funcs.len(), false, true, &cx.tnames)
}

/// 一起查的一个文件：程序自己，或者一个模块。
struct Source<'a> {
    /// 模块的名字；程序自己没有。
    module: Option<&'a str>,
    uses: &'a [ast::Use],
    types: &'a [ast::TypeDef],
    funcs: &'a [ast::FnDef],
}

fn program(file: &ast::File, modules: &[ast::Module], available: bool) -> R<ir::Program> {
    let c = &file.check;
    let mut files = vec![Source { module: None, uses: &file.uses, types: &file.types, funcs: &file.funcs }];
    files.extend(modules.iter().map(|m| Source { module: Some(&m.name), uses: &m.uses, types: &m.types, funcs: &m.funcs }));
    let (mut cx, first) = prepare(&files, Some(c), available)?;
    // 先查模块：它们有错，用它们的程序也好不了。
    let mut units = helpers(&mut cx, &files, &first)?;
    // 程序自己的文件照着写的先后查，报出来的就是文件里最靠前的那个错。
    let split = file.funcs.iter().position(|f| f.span.start > c.span.start).unwrap_or(file.funcs.len());
    for (k, f) in file.funcs.iter().enumerate().take(split) {
        units[k] = Some(cx.function(f, k)?);
    }
    let program = main(&mut cx, c)?;
    let calls = std::mem::take(&mut cx.calls);
    for (k, f) in file.funcs.iter().enumerate().skip(split) {
        units[k] = Some(cx.function(f, k)?);
    }
    cx.unused_imports()?;
    cx.unused_types()?;
    all_called(&units, &calls, &cx.sigs, file.funcs.len())?;
    acyclic(&units, &cx.sigs)?;
    instances(&mut cx, &mut units)?;
    link(program, units.into_iter().flatten().collect(), calls, &cx.sigs, file.funcs.len(), true, c.probe, &cx.tnames)
}

/// 程序自己定义的函数都要被调用到。泛型函数照着某几种类型出的那一份被调用了，就算它被调用了。
fn all_called(units: &[Option<Unit>], calls: &[(usize, Span)], sigs: &[Sig], own: usize) -> R<()> {
    let mut called = vec![false; sigs.len()];
    // 自己调用自己不算：只有它自己调用的函数，等于没有人调用。
    let inside = units.iter().enumerate().flat_map(|(owner, u)| u.iter().flat_map(move |u| u.calls.iter().filter(move |(k, _)| *k != owner)));
    for (k, _) in inside.chain(calls) {
        called[*k] = true;
        if let Some((def, _)) = &sigs[*k].of {
            called[*def] = true;
        }
    }
    match (0..own).find(|k| !called[*k]) {
        Some(k) if sigs[k].axiom.is_some() => Err(Diag::new(sigs[k].span, format!("公理 `{}` 没有被调用过", sigs[k].name)).hint("用不上就把它删掉：写着却用不到的公理，读的人会以为这个探针真的信了它")),
        Some(k) => Err(Diag::new(sigs[k].span, format!("函数 `{}` 没有被调用过", sigs[k].name)).hint("用不上就把它删掉")),
        None => Ok(()),
    }
}

/// 写出来的函数之间有没有绕圈调用。泛型函数照着类型出的各份都算在它的定义头上。
///
/// 要在出各份之前查：绕着圈的泛型函数每绕一圈类型可以大一层，一份一份出不完。
fn acyclic(units: &[Option<Unit>], sigs: &[Sig]) -> R<()> {
    let edges: Vec<Vec<(usize, Span)>> = units.iter().map(|u| u.iter().flat_map(|u| &u.calls).map(|(k, span)| (sigs[*k].of.as_ref().map_or(*k, |(def, _)| *def), *span)).collect()).collect();
    let mut state = vec![State::New; edges.len()];
    let mut order = Vec::new();
    (0..edges.len()).try_for_each(|k| visit(k, &edges, sigs, &mut state, &mut order))
}

/// 泛型函数照着用到的类型各出的那一份，把函数体查出来：就是把 `T` 当成那一种类型，照平常的办法再查一遍。
/// 查的过程里可能又用到新的一份，一直做到没有新的为止。`units` 和总表一一对应，后面空着的就是还没查的。
fn instances(cx: &mut Cx, units: &mut Vec<Option<Unit>>) -> R<()> {
    while units.len() < cx.sigs.len() {
        let i = units.len();
        let sig = &cx.sigs[i];
        let (Some(def), asked) = (sig.of.as_ref().map(|(def, _)| *def), sig.asked) else {
            units.push(None);
            continue;
        };
        let (f, file) = cx.defs[def];
        // 它是在哪个文件里定义的，就照那个文件里看得见的函数来查。
        let outer = std::mem::replace(&mut cx.file, file);
        let unit = cx.function(f, i);
        cx.file = outer;
        units.push(Some(unit.map_err(|d| match asked {
            Some(call) => d.via(call),
            None => d,
        })?));
    }
    Ok(())
}

/// 各个文件里的类型和函数：类型的定义查完；函数叫什么、收什么、交什么，和每个文件里看得见哪些函数。函数体还没看。
/// 第 0 个文件是要查的那个（程序，或者单独查的模块），它的函数排在总表的最前面。
/// 给出的 `Cx` 里，看得见的是第 0 个文件的那些。
fn prepare<'a>(files: &[Source<'a>], check: Option<&ast::Check>, available: bool) -> R<(Cx<'a>, Vec<usize>)> {
    let mut cx = Cx { locals: Vec::new(), vars: Vec::new(), scopes: Vec::new(), loops: 0, fuel: exhaust::FUEL, ret: Ty::Finding, fix: check.is_some_and(|c| c.fix), probe: check.is_none_or(|c| c.probe), buffer: None, sigs: Vec::new(), defs: Vec::new(), bound: Vec::new(), open: false, comparable: Vec::new(), compared: Vec::new(), calls: Vec::new(), params: 0, me: None, recursed: false, files: Vec::new(), file: 0, modules: files.iter().filter_map(|f| f.module.map(str::to_string)).collect(), tdecls: Vec::new(), tdefs: Vec::new(), tnames: Vec::new(), tfiles: Vec::new(), owners: files.iter().map(|f| f.module.map(str::to_string)).collect() };
    // 每句 use 指的是哪个文件。
    let targets: Vec<Vec<usize>> = (0..files.len()).map(|i| targets(files, i, available)).collect::<R<_>>()?;
    // 类型在前：函数的参数、返回值里要用到它们。
    type_scopes(&mut cx, files, &targets)?;
    define(&mut cx)?;
    let mut first = Vec::new();
    for (i, file) in files.iter().enumerate() {
        first.push(cx.sigs.len());
        // 参数和返回值里写的类型，照这个文件里看得见的来认。
        cx.file = i;
        let sigs = signatures(&mut cx, file, check.filter(|_| i == 0))?;
        cx.sigs.extend(sigs);
        cx.defs.extend(file.funcs.iter().map(|f| (f, i)));
    }
    cx.file = 0;
    for (i, target) in targets.iter().enumerate().take(files.len()) {
        let scope = imports(files, &first, target, i, check.filter(|_| i == 0))?;
        cx.files.push(scope);
    }
    Ok((cx, first))
}

/// 查各个模块里的函数。给出的表按总表的编号排，第 0 个文件的位置先空着。
fn helpers(cx: &mut Cx, files: &[Source], first: &[usize]) -> R<Vec<Option<Unit>>> {
    let mut units: Vec<Option<Unit>> = cx.sigs.iter().map(|_| None).collect();
    for (i, (file, first)) in files.iter().zip(first).enumerate().skip(1) {
        cx.file = i;
        for (j, f) in file.funcs.iter().enumerate() {
            units[first + j] = Some(cx.function(f, first + j)?);
        }
        cx.unused_imports()?;
    }
    cx.file = 0;
    Ok(units)
}

/// 一个文件里每句 `use` 指的是第几个文件。
fn targets(files: &[Source], i: usize, available: bool) -> R<Vec<usize>> {
    let me = &files[i];
    let mut out = Vec::new();
    for u in me.uses {
        let module = u.module.name.as_str();
        if let Some(theirs) = stdlib::functions().into_iter().find(|f| f.split("::").next() == Some(module)) {
            return Err(Diag::new(u.module.span, format!("`{module}` 是标准库，不是模块")).hint(format!("标准库里的函数不用引入，直接调用，比如 {theirs}(…)。去掉这一行")));
        }
        if me.module == Some(module) {
            return Err(Diag::new(u.module.span, format!("模块 `{module}` 不用引入自己")).hint("同一个文件里的函数直接调用，类型直接用。去掉这一行"));
        }
        let Some(j) = files.iter().position(|f| f.module == Some(module)) else {
            let hint = if available { format!("模块就是同一个目录下的另一个文件：{module}.wye，里面只放函数（fn）和类型（struct、enum）") } else { "这里没有模块可用。把要用的函数直接写在这个文件里：fn 名字(…) -> 类型 { … }".to_string() };
            return Err(Diag::new(u.module.span, format!("找不到模块 `{module}`")).hint(hint));
        };
        out.push(j);
    }
    Ok(out)
}

/// 各个文件里定义的类型叫什么，和每个文件里看得见哪些类型：它自己定义的，加上 `use` 引入的。定义的内容还没看。
fn type_scopes<'a>(cx: &mut Cx<'a>, files: &[Source<'a>], targets: &[Vec<usize>]) -> R<()> {
    let mut first = Vec::new();
    for (i, file) in files.iter().enumerate() {
        first.push(cx.tdecls.len());
        if let Some(extra) = file.types.get(MAX_TYPES) {
            return Err(Diag::new(extra.name.span, format!("一个文件最多定义 {MAX_TYPES} 个类型")).hint("只在一处用到的类型，拆成元组直接写在那里"));
        }
        for (j, t) in file.types.iter().enumerate() {
            let name = &t.name.name;
            if RESERVED_TYPES.contains(&name.as_str()) {
                return Err(Diag::new(t.name.span, format!("`{name}` 是 Wye 自带的名字，不能再定义一个叫这个名字的类型")).hint("给它换一个名字"));
            }
            if file.types[..j].iter().any(|other| other.name.name == *name) {
                return Err(Diag::new(t.name.span, format!("类型 `{name}` 定义了两次")).hint("两个类型不能同名；内容一样的话删掉一个"));
            }
            cx.tdecls.push((t, i));
        }
    }
    cx.tdefs = vec![None; cx.tdecls.len()];
    for (i, me) in files.iter().enumerate() {
        let mut scope: Vec<SeenType> = me.types.iter().enumerate().map(|(j, t)| SeenType { name: t.name.name.clone(), g: first[i] + j, imported: None, used: Cell::new(false) }).collect();
        for (u, j) in me.uses.iter().zip(&targets[i]) {
            let (module, them) = (u.module.name.as_str(), &files[*j]);
            for name in u.names.iter().filter(|n| upper(&n.name)) {
                let Some(at) = them.types.iter().position(|t| t.name.name == name.name) else {
                    let handed_on = them.uses.iter().any(|u| u.names.iter().any(|n| n.name == name.name));
                    let hint = if handed_on {
                        format!("`{}` 是 {module} 自己从别的模块引入的，不能转手。直接从定义它的那个模块引入", name.name)
                    } else if them.types.is_empty() {
                        format!("{module} 里没有定义类型。大写开头的名字是类型，函数的名字是小写开头的")
                    } else {
                        let theirs: Vec<&str> = them.types.iter().take(12).map(|t| t.name.name.as_str()).collect();
                        format!("{module} 里的类型有：{}{}", theirs.join("、"), if them.types.len() > theirs.len() { "……" } else { "" })
                    };
                    return Err(Diag::new(name.span, format!("模块 `{module}` 里没有类型 `{}`", name.name)).hint(hint));
                };
                let g = first[*j] + at;
                if let Some(seen) = scope.iter().find(|s| s.name == name.name) {
                    let (msg, hint) = match seen.imported {
                        None => (format!("`{}` 在这个文件里已经定义了", name.name), "自己定义的和引入的不能同名：去掉一个，或者给自己定义的那个换个名字"),
                        Some(_) if seen.g == g => (format!("`{}` 引入了两次", name.name), "去掉一个"),
                        Some(_) => (format!("已经从另一个模块引入了一个 `{}`", name.name), "两个模块里同名的类型只能引入一个：没有改名的写法"),
                    };
                    return Err(Diag::new(name.span, msg).hint(hint));
                }
                scope.push(SeenType { name: name.name.clone(), g, imported: Some(name.span), used: Cell::new(false) });
            }
        }
        cx.tfiles.push(scope);
    }
    Ok(())
}

/// 类型的写法里提到的每个名字（`Option<Token>` 里是 `Option` 和 `Token`）。
fn names_in<'t>(t: &'t ast::Type, f: &mut dyn FnMut(&'t ast::Ident)) {
    match &t.kind {
        TypeKind::Tuple(items) => items.iter().for_each(|item| names_in(item, f)),
        TypeKind::Array { item, .. } => names_in(item, f),
        TypeKind::Named { name, args } => {
            f(name);
            args.iter().for_each(|arg| names_in(arg, f));
        }
    }
}

/// 把各个类型的定义查出来。一个定义只能提到已经查完的定义，所以先排好先后：被提到的在前。
/// 绕回到自己的排不出来——那就是自己套自己。
fn define(cx: &mut Cx) -> R<()> {
    let mut edges: Vec<Vec<(usize, Span)>> = Vec::new();
    for (decl, file) in &cx.tdecls {
        let mut out = Vec::new();
        let mut note = |id: &ast::Ident| {
            if let Some(seen) = cx.tfiles[*file].iter().find(|s| s.name == id.name) {
                seen.used.set(true);
                out.push((seen.g, id.span));
            }
        };
        match &decl.kind {
            ast::TypeDefKind::Struct(fields) => fields.iter().for_each(|f| names_in(&f.ty, &mut note)),
            ast::TypeDefKind::Enum(variants) => variants.iter().flat_map(|v| &v.fields).for_each(|t| names_in(t, &mut note)),
        }
        edges.push(out);
    }
    let mut state = vec![State::New; edges.len()];
    let mut order = Vec::new();
    for g in 0..edges.len() {
        settle(g, &edges, &cx.tdecls, &mut state, &mut order)?;
    }
    for (id, g) in order.into_iter().enumerate() {
        let (decl, file) = cx.tdecls[g];
        cx.file = file;
        let def = cx.definition(decl, id as u32)?;
        // 核心表示里的叫法：模块里的带着模块名，和函数一样。
        cx.tnames.push(match &cx.owners[file] {
            Some(module) => format!("{module}::{}", decl.name.name),
            None => decl.name.name.clone(),
        });
        cx.tdefs[g] = Some(Arc::new(def));
    }
    cx.file = 0;
    Ok(())
}

/// 先排它提到的，再排它自己。走回到一个还没排完的类型，就是自己套自己。
/// 最多走到读进来的类型个数那么深，每层只占几十个字节。
fn settle(g: usize, edges: &[Vec<(usize, Span)>], decls: &[(&ast::TypeDef, usize)], state: &mut [State], order: &mut Vec<usize>) -> R<()> {
    if state[g] != State::New {
        return Ok(());
    }
    state[g] = State::Open;
    for (dep, span) in &edges[g] {
        if state[*dep] == State::Open {
            let (me, it) = (&decls[g].0.name.name, &decls[*dep].0.name.name);
            let msg = if *dep == g { format!("类型 `{me}` 里面又有它自己") } else { format!("类型 `{it}` 绕了一圈，里面又有它自己（经过 `{me}`）") };
            return Err(Diag::new(*span, msg).hint(NO_SELF));
        }
        settle(*dep, edges, decls, state, order)?;
    }
    state[g] = State::Done;
    order.push(g);
    Ok(())
}

/// struct 的值怎么写：`Token { kind: …, text: … }`。
fn record_usage(def: &TypeDef) -> String {
    let members: Vec<String> = def.only().map(|v| v.names.iter().map(|name| format!("{name}: …")).collect()).unwrap_or_default();
    format!("{} {{ {} }}", def.name(), members.join(", "))
}

/// enum 有哪几种情况：`Lex::Word(Token)、Lex::End`。
fn variants_usage(def: &TypeDef) -> String {
    let mut out: Vec<String> = def
        .variants()
        .iter()
        .take(8)
        .map(|v| match v.fields.as_slice() {
            [] => format!("{}::{}", def.name(), v.name),
            fields => format!("{}::{}({})", def.name(), v.name, fields.iter().map(Ty::to_string).collect::<Vec<_>>().join(", ")),
        })
        .collect();
    if def.variants().len() > out.len() {
        out.push("……".to_string());
    }
    out.join("、")
}

/// 一个文件里看得见的函数：它自己定义的，加上 `use` 引入的。大写开头的名字是类型，不在这里（见 [`type_scopes`]）。
fn imports(files: &[Source], first: &[usize], targets: &[usize], i: usize, check: Option<&ast::Check>) -> R<Vec<Visible>> {
    let me = &files[i];
    let mut scope: Vec<Visible> = me.funcs.iter().enumerate().map(|(j, f)| Visible { name: f.name.name.clone(), k: first[i] + j, imported: None, used: false }).collect();
    for (u, j) in me.uses.iter().zip(targets) {
        let (module, j) = (u.module.name.as_str(), *j);
        let them = &files[j];
        for name in u.names.iter().filter(|n| !upper(&n.name)) {
            let Some(at) = them.funcs.iter().position(|f| f.name.name == name.name) else {
                let handed_on = them.uses.iter().any(|u| u.names.iter().any(|n| n.name == name.name));
                let hint = if handed_on {
                    format!("`{}` 是 {module} 自己从别的模块引入的，不能转手。直接从定义它的那个模块引入", name.name)
                } else if them.funcs.is_empty() {
                    format!("{module} 里没有函数，只有类型。类型的名字是大写开头的")
                } else {
                    let theirs: Vec<&str> = them.funcs.iter().take(12).map(|f| f.name.name.as_str()).collect();
                    format!("{module} 里有：{}{}", theirs.join("、"), if them.funcs.len() > theirs.len() { "……" } else { "" })
                };
                return Err(Diag::new(name.span, format!("模块 `{module}` 里没有函数 `{}`", name.name)).hint(hint));
            };
            let k = first[j] + at;
            if let Some(seen) = scope.iter().find(|v| v.name == name.name) {
                let (msg, hint) = match seen.imported {
                    None => (format!("`{}` 在这个文件里已经定义了", name.name), "自己定义的和引入的不能同名：去掉一个，或者给自己定义的那个换个名字"),
                    Some(_) if seen.k == k => (format!("`{}` 引入了两次", name.name), "去掉一个"),
                    Some(_) => (format!("已经从另一个模块引入了一个 `{}`", name.name), "两个模块里同名的函数只能引入一个：没有改名的写法"),
                };
                return Err(Diag::new(name.span, msg).hint(hint));
            }
            if let Some(c) = check.filter(|c| c.name.name == name.name) {
                return Err(Diag::new(name.span, format!("引入的函数不能和{}同名：`{}`", kind(c), name.name)).hint(format!("给{}换一个名字", kind(c))));
            }
            scope.push(Visible { name: name.name.clone(), k, imported: Some(name.span), used: false });
        }
    }
    Ok(scope)
}

/// 报错里怎么称呼它。
fn kind(c: &ast::Check) -> &'static str {
    if c.probe {
        "探针"
    } else if c.fix {
        "修复"
    } else {
        "检查"
    }
}

/// 文件里的那一项检查、探针或者修复。
fn main(cx: &mut Cx, c: &ast::Check) -> R<ir::Program> {
    let ret = cx.resolve(&c.ret)?;
    if c.probe {
        return probe(cx, c, ret);
    }
    // 检查给出 Finding，修复给出 Outcome。
    let want = if c.fix { Ty::Outcome } else { Ty::Finding };
    cx.ret = want.clone();
    if ret != want {
        return Err(if c.fix {
            Diag::new(c.ret.span, format!("fix 只能返回 Outcome，这里写的是 {ret}")).hint("写成 fix 名字() -> Outcome")
        } else {
            Diag::new(c.ret.span, format!("阶段一的 check 只能返回 Finding，这里写的是 {ret}")).hint("写成 check 名字() -> Finding")
        });
    }
    let body = cx.block(&c.body, Some(&want))?;
    match &body.ty {
        Ty::Never => {}
        got if *got == want => {}
        Ty::Unit => {
            let end = c.body.span.end;
            let span = Span { start: end.saturating_sub(1), end };
            return Err(if c.fix {
                Diag::new(span, "修复走到这里就结束了，还没有给出结论").hint("在最后写上结论，比如 Outcome::nothing(\"本来就是好的\")（什么都没改）")
            } else {
                Diag::new(span, "检查走到这里就结束了，还没有给出结论").hint("在最后写上结论，比如 Finding::pass()（没发现问题）")
            });
        }
        other => {
            let span = c.body.tail.as_ref().map_or(c.body.span, |e| value_span(e));
            return Err(if c.fix {
                Diag::new(span, format!("fix 最后要给出一个 Outcome，这里是 {other}")).hint(OUTCOMES)
            } else {
                Diag::new(span, format!("check 最后要给出一个 Finding，这里是 {other}")).hint("结论用 Finding::pass()、Finding::hit(\"说明\") 或 Finding::skipped(\"说明\") 来写")
            });
        }
    }
    // 回执有没有在每条路上恰好交代一次。排在“变量没用过”的前面：没交代的回执多半也是没用过的变量，要说的是前一件事。
    if c.fix {
        let decls: Vec<Span> = cx.vars.iter().map(|v| v.span).collect();
        once::check(&body, &cx.locals, &decls)?;
    }
    let locals = cx.finish()?;
    Ok(ir::Program { name: c.name.name.clone(), at: at(c.name.span), params: Vec::new(), outs: 0, ret, contract: contract(&c.contract), types: Vec::new(), locals, funcs: Vec::new(), body, proofs: Vec::new(), moving: false, invariants: Vec::new() })
}

/// 函数和探针能收、能交的东西。
const DATA: &str = "只能是数据：Int、Bool、Str，和由它们拼成的 Option、Result、元组、自己定义的类型";

/// 一个文件里每个函数的名字、参数和交出来的类型。函数体还没看。
fn signatures(cx: &mut Cx, file: &Source, check: Option<&ast::Check>) -> R<Vec<Sig>> {
    if let Some(extra) = file.funcs.get(MAX_FUNCS) {
        return Err(Diag::new(extra.name.span, format!("一个文件最多 {MAX_FUNCS} 个函数")).hint("只用了一次的函数，把它的内容直接写到调用的地方"));
    }
    if let Some(extra) = file.funcs.iter().filter(|f| f.axiom.is_some()).nth(MAX_AXIOMS) {
        return Err(Diag::new(extra.name.span, format!("一个探针最多用 {MAX_AXIOMS} 条公理")).hint("每一条公理都是没有核对、先信着的东西，读的人要一条一条看。能自己写的函数就自己写"));
    }
    let mut out: Vec<Sig> = Vec::new();
    for f in file.funcs {
        let name = &f.name.name;
        if let Some(c) = check.filter(|c| c.name.name == *name) {
            return Err(Diag::new(f.name.span, format!("函数不能和{}同名：`{name}`", kind(c))).hint("给函数换一个名字"));
        }
        if out.iter().any(|s| s.name == *name) {
            return Err(Diag::new(f.name.span, format!("函数 `{name}` 定义了两次")).hint("两个函数不能同名；内容一样的话删掉一个"));
        }
        if let Some(extra) = f.params.get(MAX_PARAMS) {
            return Err(Diag::new(extra.name.span, format!("函数最多 {MAX_PARAMS} 个参数")));
        }
        // 查泛型函数的定义：类型参数就是它自己，不知道是哪一种。
        cx.bound = f.generics.iter().filter_map(|g| g.name.name.bytes().next()).map(|c| (c, Ty::Param(c))).collect();
        let sig = signature(cx, file.module, f, None);
        cx.bound.clear();
        out.push(sig?);
    }
    Ok(out)
}

/// 一个函数的参数和交出来的类型。类型参数是什么，照 `cx.bound` 里现在记着的。
///
/// `open` 是泛型函数照定义查出来的那一份签名：给了它，就是在照着某几种类型出一份，
/// `cx.bound` 里记着的是那几种类型，出来的签名里已经没有类型参数。
fn signature(cx: &Cx, module: Option<&str>, f: &ast::FnDef, open: Option<&Sig>) -> R<Sig> {
    let name = &f.name.name;
    {
        let mut params: Vec<(String, Ty)> = Vec::new();
        let mut needs: Vec<ir::Need> = Vec::new();
        for (i, p) in f.params.iter().enumerate() {
            if params.iter().any(|(n, _)| *n == p.name.name) {
                return Err(Diag::new(p.name.span, format!("参数 `{}` 写了两次", p.name.name)));
            }
            if let (Some(mark), ast::TypeKind::Array { item, max }) = (p.lent, &p.ty.kind) {
                let ty = borrowed(cx, f, p, mark, item, max)?;
                needs.push(ir::Need::Buffer);
                params.push((p.name.name.clone(), ty));
                continue;
            }
            let ty = cx.resolve(&p.ty)?;
            // 写的类型里有类型参数的，有没有文字要看是哪一种：max 可以先写着，用到的那一种没有文字就不算它。
            let generic = ty.has_param() || open.is_some_and(|o| o.params.get(i).is_some_and(|(_, written)| written.has_param()));
            if let Some(max) = p.max.filter(|_| !ty.has_text() && !generic) {
                return Err(Diag::new(max.span, format!("参数 `{}` 是 {ty}，里面没有文字，不写 max", p.name.name)).hint(format!("max 说的是文字最长多少字节。Int 参数的范围写在 requires 里：requires {0} >= 0 && {0} <= 64", p.name.name)));
            }
            needs.push(match p.max {
                Some(max) if ty.has_text() || ty.has_param() => ir::Need::Max(max.value),
                _ => ir::Need::Any,
            });
            if !data(&ty) {
                return Err(Diag::new(p.ty.span, format!("函数的参数不能是 {ty}")).hint(match ty {
                    Ty::Seq(_) => "一串值传不进函数。把那段文字（Str）传进去，在函数里面再 .lines() 或 .split(\"…\")".to_string(),
                    _ if ty.has_array() => format!("数组传不进函数。把要用的那几个成员取出来再传：f(parts[0], parts[1])。探针里的缓冲区可以借给函数：{}: &mut {ty}", p.name.name),
                    Ty::Listener | Ty::Proc => "把要用的那几项取出来再传：端口号、进程名这些".to_string(),
                    _ => format!("参数{DATA}"),
                }));
            }
            params.push((p.name.name.clone(), ty));
        }
        let ret = cx.resolve(&f.ret)?;
        if !data(&ret) {
            return Err(Diag::new(f.ret.span, format!("函数交不出 {ret}")).hint(match ret {
                Ty::Finding => "结论只能由 check 自己下。让函数交出 Bool 或 Option<…>，由 check 决定写哪一个 Finding".to_string(),
                Ty::Outcome => "结论只能由 fix 自己下。让函数交出 Bool 或 Option<…>，由 fix 决定写哪一个 Outcome".to_string(),
                Ty::Unit => "函数碰不了系统，什么都不交出来就等于什么都没做。写明它交出什么，比如 -> Bool".to_string(),
                _ if ret.has_array() => "函数交不出数组。要几个值就交一个元组：-> (Str, Str)".to_string(),
                _ => format!("交出来的{DATA}"),
            }));
        }
        // 每个类型参数都要在参数的类型里出现：调用的地方是从给的参数看出它是哪一种的。
        let (mut generics, mut eq) = (Vec::new(), Vec::new());
        for g in f.generics.iter().filter(|_| open.is_none()) {
            let Some(letter) = g.name.name.bytes().next() else { continue };
            if !params.iter().any(|(_, t)| mentions(t, letter)) {
                return Err(Diag::new(g.name.span, format!("类型参数 `{}` 没有出现在参数的类型里", g.name.name)).hint(format!("调用的时候不写类型参数，{0} 是哪一种是从给的参数看出来的，所以至少要有一个参数的类型里有它，比如 x: {0} 或 x: Option<{0}>。用不上就去掉", g.name.name)));
            }
            generics.push(letter);
            eq.push(g.eq.is_some());
        }
        // 公理：函数体在程序外面。它交出来的值、花的步数都是信着的，所以能写的比函数窄。
        if let Some(axiom) = &f.axiom {
            rules::axiom_name(name).map_err(|p| Diag::new(f.name.span, p.msg).hint(p.hint))?;
            // 外面的代码不认识程序自己定义的类型。
            if let Some(span) = f.params.iter().zip(&params).find(|(_, (_, ty))| ty.has_def()).map(|(p, _)| p.ty.span).or_else(|| ret.has_def().then_some(f.ret.span)) {
                return Err(Diag::new(span, "公理收的、交的里面不能有自己定义的类型").hint("外面的代码不认识这个程序自己定义的类型。拆开来传：Int、Bool、Str，和由它们拼成的 Option、Result、元组"));
            }
            if axiom.steps == 0 || axiom.steps > MAX_AXIOM_STEPS {
                return Err(Diag::new(axiom.span, format!("公理调用一次记的步数要在 1 到 {MAX_AXIOM_STEPS} 之间")).hint("这个数是信着的：算探针最坏多少步的时候，每调用一次就记这么多。照外面那段代码最坏的情况估一个数"));
            }
            // 交出来的值里有文字：最长多少要写明。核对的一方看不到那段文字是怎么来的，只能照这个数算。
            match f.ret_max {
                None if ret.has_text() => {
                    return Err(Diag::new(f.ret.span, format!("公理交出来的 {ret} 里有文字，却没有写最长多少字节")).hint(format!(
                        "写成 -> {ret} max 64。外面的代码交出来的文字，核对的一方看不到它是怎么来的，只能照这个数算；执行的时候每次都量一遍，比这长的那一次调用就没有结果。它该是从给它的文字里切出来的一段，或者一段写死的文字"
                    )));
                }
                Some(max) if !ret.has_text() => {
                    return Err(Diag::new(max.span, format!("公理交出来的是 {ret}，里面没有文字，不写 max")).hint("max 说的是交出来的文字最长多少字节。Int 的范围写在 ensures 里：ensures result >= 0 && result <= 64"));
                }
                _ => {}
            }
        }
        let contract = fn_contract(f, &params, &ret, needs, open)?;
        let recur = recursion(f, &params, contract.as_ref())?;
        Ok(Sig { name: name.clone(), module: module.map(str::to_string), span: f.name.span, params, ret, contract, generics, eq, of: None, asked: None, axiom: f.axiom.map(|a| ir::Outside { steps: a.steps, max: f.ret_max.map(|m| m.value) }), recur })
    }
}

/// 函数的一个参数是借来的缓冲区：`nodes: &mut [Node; max 4096]`。给出缓冲区的类型。
fn borrowed(cx: &Cx, f: &ast::FnDef, p: &ast::FnParam, mark: Span, item: &ast::Type, max: &ast::Max) -> R<Ty> {
    let name = &p.name.name;
    if f.axiom.is_some() {
        return Err(Diag::new(mark, "公理收不了缓冲区").hint("外面的代码只收得到值：Int、Bool、Str，和由它们拼成的 Option、Result、元组。交回来的由探针自己放进缓冲区"));
    }
    if let Some(g) = f.generics.first() {
        return Err(Diag::new(mark, "泛型函数收不了缓冲区").hint(format!("把 {} 换成具体的类型，去掉尖括号：{name}: &mut [Int; max 64]", g.name.name)));
    }
    if let Some(extra) = p.max {
        return Err(Diag::new(extra.span, "缓冲区后面不写 max").hint(format!("最多几个成员写在方括号里：{name}: &mut [Int; max 64]。成员里的文字不用另写最长多少")));
    }
    cx.buffer_type(&p.ty, item, max)
}

/// 函数自己的契约：参数上的 `max`、`requires`、`ensures`，写了任何一样就是带契约的。
///
/// 这里只把写的东西变成范围和关系，核对它写得成样子；守不守得住是预算那一层的事。
/// 条件不当普通的表达式查：里面的名字是参数和 `result`，能写的只有名字、数字拼成的一次式子之间比大小。
/// 只提到一个名字的一条变成那个名字的范围；提到两个以上的是一条关系。
fn fn_contract(f: &ast::FnDef, params: &[(String, Ty)], ret: &Ty, mut needs: Vec<ir::Need>, open: Option<&Sig>) -> R<Option<ir::FnContract>> {
    const FULL: (i64, i64) = (i64::MIN, i64::MAX);
    // 泛型函数照着没有文字的类型出的那一份，参数上的 max 不算数：别的什么都没写的话，它就不是带契约的函数。
    // 公理一定带契约（哪怕什么都没说）：调用的地方没有函数体可走，只能照契约来。
    if f.axiom.is_none() && f.requires.is_none() && f.ensures.is_none() && needs.iter().all(|n| *n == ir::Need::Any) {
        return Ok(None);
    }
    let (mut relations, mut promises) = (Vec::new(), Vec::new());
    // 带契约的函数单独核对，看不到调用的地方给了什么：收多长的文字要自己写明。
    if let Some((i, (p, (name, ty)))) = f.params.iter().zip(params).enumerate().find(|(_, (p, (_, ty)))| p.max.is_none() && ty.has_text() && !lent(ty)) {
        const WHY: &str = "带契约的函数（参数上写了 max，或者写了 requires、ensures，或者收一个缓冲区）只核对一次，不看调用的地方，所以每个有文字的参数都要写明最长多少";
        let hint = match open.and_then(|o| o.params.get(i)) {
            _ if f.axiom.is_some() => format!("写成 {name}: {ty} max 4K。公理的函数体不在这里，核对的一方只看得到契约，所以每个有文字的参数都要写明最长多少：给它的文字比这长的调用过不了"),
            Some((_, written)) if written.has_param() => format!("写成 {name}: {written} max 4K。这一次调用里它是 {ty}，里面有文字。{WHY}；用到的类型里没有文字的时候，这个 max 不算数"),
            _ => format!("写成 {name}: {ty} max 4K。{WHY}"),
        };
        return Err(Diag::new(p.name.span, format!("参数 `{name}` 没有写最长多少字节")).hint(hint));
    }
    if let Some(e) = &f.requires {
        let mut found = Vec::new();
        conditions(e, "requires", params.first().map_or("n", |(n, _)| n.as_str()), &mut found)?;
        // requires 里提到的名字：得是这个函数的 Int 参数。给出它是第几个。
        let param = |name: &ast::Ident| {
            let Some(i) = params.iter().position(|(n, _)| *n == name.name) else {
                let hint = if name.name == "result" { "requires 说的是对参数的要求。对交出来的值的保证写在 ensures 里" } else { "requires 说的是对参数的要求，只能提这个函数的参数" };
                return Err(Diag::new(name.span, format!("`{}` 不是这个函数的参数", name.name)).hint(hint));
            };
            if params[i].1 != Ty::Int {
                let hint = if lent(&params[i].1) { "契约里不提缓冲区。它现在有几个，在函数里用 .len() 看；调用的地方要保证的，另传一个 Int 参数".to_string() } else if params[i].1.has_text() { format!("文字最长多少写在参数上：{}: {} max 4K", name.name, params[i].1) } else { "requires 里只能拿 Int 参数比大小".to_string() };
                return Err(Diag::new(name.span, format!("requires 只能限制 Int 参数，`{}` 是 {}", name.name, param_ty(&params[i].1))).hint(hint));
            }
            Ok(i)
        };
        for cond in found {
            match cond {
                Cond::Range(name, range) => {
                    let i = param(name)?;
                    let now = if let ir::Need::Within(lo, hi) = needs[i] { (lo, hi) } else { FULL };
                    let (lo, hi) = (now.0.max(range.0), now.1.min(range.1));
                    if lo > hi {
                        return Err(Diag::new(e.span, format!("requires 里对 `{}` 的几条要求凑不到一起：没有哪个数都满足", name.name)).hint("这样的函数没法调用。看看大于、小于是不是写反了"));
                    }
                    needs[i] = ir::Need::Within(lo, hi);
                }
                Cond::Rel(names, constant, span) => {
                    let mut terms = Vec::new();
                    for (name, coef) in names {
                        terms.push((param(name)? as u32, coef));
                    }
                    terms.sort_unstable();
                    relations.push(ir::Rel { terms, result: 0, constant, at: at(span) });
                }
            }
        }
        if relations.len() > MAX_RELS {
            return Err(Diag::new(e.span, format!("requires 里参数之间的关系最多写 {MAX_RELS} 条")).hint("留下函数里真的用得到的那几条"));
        }
    }
    let mut ensures = None;
    if let Some(e) = &f.ensures {
        if *ret != Ty::Int {
            return Err(Diag::new(e.span, format!("ensures 现在只能写在交出 Int 的函数上，这个函数交出的是 {ret}")).hint("ensures 说的是交出来的数在什么范围里，比如 ensures result >= 0 && result <= 64。用不上就去掉"));
        }
        if let Some(p) = f.params.iter().find(|p| p.name.name == "result") {
            return Err(Diag::new(p.name.span, "写了 ensures 的函数，参数不能叫 result").hint("ensures 里的 result 指的是函数交出来的值。给参数换个名字"));
        }
        let mut found = Vec::new();
        conditions(e, "ensures", "result", &mut found)?;
        // 每一条都得说到结果：只说参数的那种，要么是对参数的要求（该写在 requires 里），要么什么都没说。
        let aside = |name: &ast::Ident| {
            let hint = format!("ensures 说的是结果。对参数的要求写在 requires 里；结果和参数的关系可以写，比如 ensures result <= {}", name.name);
            Diag::new(name.span, format!("ensures 的每一条都要提到 result（函数交出来的值），这一条只提了 `{}`", name.name)).hint(hint)
        };
        let (mut lo, mut hi) = FULL;
        for cond in found {
            match cond {
                Cond::Range(name, _) if name.name != "result" => return Err(aside(name)),
                Cond::Range(_, range) => (lo, hi) = (lo.max(range.0), hi.min(range.1)),
                Cond::Rel(names, constant, span) => {
                    let (mut terms, mut result) = (Vec::new(), 0);
                    for (name, coef) in &names {
                        if name.name == "result" {
                            result = *coef;
                            continue;
                        }
                        let Some(i) = params.iter().position(|(n, _)| *n == name.name) else {
                            return Err(Diag::new(name.span, format!("`{}` 不是这个函数的参数", name.name)).hint("ensures 里只能提 result（函数交出来的值）和这个函数的参数"));
                        };
                        if params[i].1 != Ty::Int {
                            return Err(Diag::new(name.span, format!("ensures 里只能拿 Int 参数和结果比，`{}` 是 {}", name.name, params[i].1)).hint("去掉这一条；或者只写结果自己的范围：ensures result >= 0 && result <= 64"));
                        }
                        terms.push((i as u32, *coef));
                    }
                    if result == 0 {
                        return Err(aside(names[0].0));
                    }
                    terms.sort_unstable();
                    promises.push(ir::Rel { terms, result, constant, at: at(span) });
                }
            }
        }
        if lo > hi {
            return Err(Diag::new(e.span, "ensures 里的几条凑不到一起：没有哪个数都满足").hint("看看大于、小于是不是写反了"));
        }
        if promises.len() > MAX_RELS {
            return Err(Diag::new(e.span, format!("ensures 里结果和参数之间的关系最多写 {MAX_RELS} 条")).hint("留下调用的地方真的用得到的那几条"));
        }
        if (lo, hi) != FULL {
            ensures = Some(ir::Promise { lo, hi, at: at(e.span) });
        }
    }
    Ok(Some(ir::FnContract { needs, ensures, relations, promises }))
}

/// 契约里的一条条件说的是什么。
enum Cond<'a> {
    /// 一个名字在一个范围里（两头都含）。
    Range(&'a ast::Ident, (i64, i64)),
    /// 几个名字之间的关系：`Σ 系数 × 名字 + 常数 ≤ 0`。至少提到两个名字，系数都不是 0。
    Rel(Vec<(&'a ast::Ident, i64)>, i64, Span),
}

/// 条件的一边：几个名字各乘上系数，加上一个常数。算的时候用宽的整数，最后再看装不装得下。
type Side<'a> = (Vec<(&'a ast::Ident, i128)>, i128);

/// 把条件的一边读成一次式子。读不成（有函数调用、两个名字相乘……）就是 `None`。
fn side(e: &ast::Expr) -> R<Option<Side<'_>>> {
    let big = || Diag::new(e.span, "这一条里的数太大了，算不下来").hint("Int 是 64 位有符号整数；条件里的系数和常数也得在这个范围里");
    fn scale(side: Side<'_>, by: i128) -> Option<Side<'_>> {
        let terms = side.0.into_iter().map(|(name, c)| Some((name, c.checked_mul(by)?))).collect::<Option<Vec<_>>>()?;
        Some((terms, side.1.checked_mul(by)?))
    }
    Ok(Some(match &e.kind {
        ExprKind::Int(n) => (Vec::new(), i128::from(*n)),
        ExprKind::Path(segs) if segs.len() == 1 && !upper(&segs[0].name) => (vec![(&segs[0], 1)], 0),
        ExprKind::Unary { op: UnOp::Neg, expr } => {
            let Some(inner) = side(expr)? else { return Ok(None) };
            scale(inner, -1).ok_or_else(big)?
        }
        ExprKind::Binary { op: op @ (BinOp::Add | BinOp::Sub), lhs, rhs } => {
            let (Some((mut terms, constant)), Some(right)) = (side(lhs)?, side(rhs)?) else { return Ok(None) };
            let (more, c) = scale(right, if *op == BinOp::Add { 1 } else { -1 }).ok_or_else(big)?;
            for (name, coef) in more {
                match terms.iter_mut().find(|(n, _)| n.name == name.name) {
                    Some((_, sum)) => *sum = sum.checked_add(coef).ok_or_else(big)?,
                    None => terms.push((name, coef)),
                }
            }
            (terms, constant.checked_add(c).ok_or_else(big)?)
        }
        ExprKind::Binary { op: BinOp::Mul, lhs, rhs } => {
            let (Some(left), Some(right)) = (side(lhs)?, side(rhs)?) else { return Ok(None) };
            // 乘法的一边得是一个数：两个名字相乘不是一次式子。
            if left.0.is_empty() {
                scale(right, left.1).ok_or_else(big)?
            } else if right.0.is_empty() {
                scale(left, right.1).ok_or_else(big)?
            } else {
                return Ok(None);
            }
        }
        _ => return Ok(None),
    }))
}

/// 契约里的条件：一条条比大小，用 `&&` 连起来。比的两边是名字、数字用 `+`、`-` 和“乘一个数字”拼起来的式子。
/// 只提到一个名字的一条，给出那个名字被限制在什么范围里（两头都含）；提到两个以上的，给出它们之间的关系。
/// 一条条件最多套到语法树的深度上限那么深，解析时已经卡过。
fn conditions<'a>(e: &'a ast::Expr, word: &str, example: &str, out: &mut Vec<Cond<'a>>) -> R<()> {
    let shape = || Diag::new(e.span, format!("{word} 里只能写名字、数字拼成的式子比大小，用 && 连起来")).hint(format!("比如 {word} {example} >= 0 && {example} <= 64，或者两个名字之间的关系：a <= b、a + 1 < 2 * b。||、!=、函数调用、两个名字相乘都不能写"));
    let name = |e: &'a ast::Expr| match &e.kind {
        ExprKind::Path(segs) if segs.len() == 1 && !upper(&segs[0].name) => Some(&segs[0]),
        _ => None,
    };
    let number = |e: &ast::Expr| match &e.kind {
        ExprKind::Int(n) => int(*n, false, e.span).map(Some),
        ExprKind::Unary { op: UnOp::Neg, expr } => match expr.kind {
            ExprKind::Int(n) => int(n, true, e.span).map(Some),
            _ => Ok(None),
        },
        _ => Ok(None),
    };
    let ExprKind::Binary { op, lhs, rhs } = &e.kind else { return Err(shape()) };
    if *op == BinOp::And {
        conditions(lhs, word, example, out)?;
        return conditions(rhs, word, example, out);
    }
    let never = || Diag::new(e.span, "这一条永远不成立：没有这样的 Int").hint("Int 是 64 位有符号整数。看看大于、小于是不是写反了");
    let always = || Diag::new(e.span, "这一条什么都没有限制：任何 Int 都满足").hint("去掉这一条");
    // 统一成“名字 op 数字”：数字在左边时把比较反过来，3 < n 就是 n > 3。
    let (who, c, op) = match (name(lhs), number(rhs)?, name(rhs), number(lhs)?) {
        (Some(who), Some(c), _, _) => (who, c, *op),
        (_, _, Some(who), Some(c)) => {
            let flipped = match op {
                BinOp::Lt => BinOp::Gt,
                BinOp::Le => BinOp::Ge,
                BinOp::Gt => BinOp::Lt,
                BinOp::Ge => BinOp::Le,
                other => *other,
            };
            (who, c, flipped)
        }
        _ => {
            // 别的写法：两边各读成一次式子，移到一边，成了“式子 ≤ 0”。都是整数，所以 a < b 就是 a - b + 1 ≤ 0。
            let (Some((mut terms, constant)), Some((right, c))) = (side(lhs)?, side(rhs)?) else { return Err(shape()) };
            let big = || Diag::new(e.span, "这一条里的数太大了，算不下来").hint("Int 是 64 位有符号整数；条件里的系数和常数也得在这个范围里");
            for (name, coef) in right {
                match terms.iter_mut().find(|(n, _)| n.name == name.name) {
                    Some((_, sum)) => *sum = sum.checked_sub(coef).ok_or_else(big)?,
                    None => terms.push((name, coef.checked_neg().ok_or_else(big)?)),
                }
            }
            terms.retain(|(_, coef)| *coef != 0);
            let constant = constant.checked_sub(c).ok_or_else(big)?;
            // 每一项是（要不要整个反号，常数上再加多少）。
            let forms: &[(bool, i128)] = match op {
                BinOp::Le => &[(false, 0)],
                BinOp::Lt => &[(false, 1)],
                BinOp::Ge => &[(true, 0)],
                BinOp::Gt => &[(true, 1)],
                BinOp::Eq => &[(false, 0), (true, 0)],
                _ => return Err(shape()),
            };
            for (flip, more) in forms {
                let sign = if *flip { -1 } else { 1 };
                let k = constant.checked_mul(sign).and_then(|k| k.checked_add(*more)).ok_or_else(big)?;
                match terms.as_slice() {
                    [] => return Err(Diag::new(e.span, "这一条里没有提到任何名字：它要么永远成立，要么永远不成立").hint("去掉这一条")),
                    // 只有一个名字：a × 名字 + k ≤ 0，就是这个名字的一个范围。
                    [(who, a)] => {
                        let a = a.checked_mul(sign).ok_or_else(big)?;
                        let minus_k = k.checked_neg().ok_or_else(big)?;
                        let (lo, hi) = if a > 0 { (i128::from(i64::MIN), minus_k.div_euclid(a)) } else { (-minus_k.div_euclid(-a), i128::from(i64::MAX)) };
                        if hi < i128::from(i64::MIN) || lo > i128::from(i64::MAX) {
                            return Err(never());
                        }
                        let (lo, hi) = (lo.max(i128::from(i64::MIN)) as i64, hi.min(i128::from(i64::MAX)) as i64);
                        if (lo, hi) == (i64::MIN, i64::MAX) {
                            return Err(always());
                        }
                        out.push(Cond::Range(who, (lo, hi)));
                    }
                    many => {
                        let fit = |n: i128| i64::try_from(n).map_err(|_| big());
                        let names = many.iter().map(|(name, coef)| Ok((*name, fit(coef.checked_mul(sign).ok_or_else(big)?)?))).collect::<R<Vec<_>>>()?;
                        out.push(Cond::Rel(names, fit(k)?, e.span));
                    }
                }
            }
            return Ok(());
        }
    };
    let range = match op {
        BinOp::Lt => c.checked_sub(1).map(|hi| (i64::MIN, hi)),
        BinOp::Le => Some((i64::MIN, c)),
        BinOp::Gt => c.checked_add(1).map(|lo| (lo, i64::MAX)),
        BinOp::Ge => Some((c, i64::MAX)),
        BinOp::Eq => Some((c, c)),
        _ => return Err(shape()),
    };
    match range {
        None => Err(never()),
        Some((i64::MIN, i64::MAX)) => Err(always()),
        Some(range) => {
            out.push(Cond::Range(who, range));
            Ok(())
        }
    }
}

/// 把查完的函数接到程序上：排好先后（被调用的在前），变量和函数的编号改成整个程序里的。
///
/// `units` 按总表的编号排，最前面的 `own` 个是这个文件自己定义的，后面是读进来的模块里的。
/// 模块里的函数只带用得到的。`whole` 是说这是一个完整的程序（不是单独查的模块）：
/// 它自己定义的函数都要被调用到，接好以后的函数个数有上限。
///
/// `buffers` 是说函数里能不能有缓冲区：探针和单独查的模块可以；检查和修复不行——模块里的函数用了缓冲区，
/// 要到这里知道了是谁在用它，才说得出来。
#[allow(clippy::too_many_arguments)]
fn link(mut program: ir::Program, units: Vec<Unit>, calls: Vec<(usize, Span)>, sigs: &[Sig], own: usize, whole: bool, buffers: bool, names: &[String]) -> R<ir::Program> {
    if units.is_empty() {
        retype(&mut program, names)?;
        return Ok(program);
    }
    let n = units.len();
    // 排先后：被调用的在前。有没有绕圈在这之前已经查过了（`acyclic`），这里不会再报。
    let edges: Vec<Vec<(usize, Span)>> = units.iter().map(|u| u.calls.clone()).collect();
    // 从写出来的函数挨个排下去。泛型函数照着类型出的各份，排在它的定义所在的位置上：
    // 和把那几份手写在那里排出来的一样。
    let mut state = vec![State::New; n];
    let mut order = Vec::new();
    for k in (0..n).filter(|k| sigs[*k].of.is_none()) {
        if sigs[k].generics.is_empty() {
            visit(k, &edges, sigs, &mut state, &mut order)?;
            continue;
        }
        for copy in (0..n).filter(|i| sigs[*i].of.as_ref().is_some_and(|(def, _)| *def == k)) {
            visit(copy, &edges, sigs, &mut state, &mut order)?;
        }
    }
    // 用得到的：这个文件自己定义的、程序体调用的，和它们一路调用下去的。
    // 泛型函数的定义不带：带的是照着用到的类型出的那几份。
    let mine = |k: &usize| sigs[*k].of.as_ref().map_or(*k, |(def, _)| *def) < own;
    let mut needed = vec![false; n];
    let mut todo: Vec<usize> = (0..n).filter(mine).chain(calls.iter().map(|(k, _)| *k)).collect();
    while let Some(k) = todo.pop() {
        if sigs[k].generics.is_empty() && !std::mem::replace(&mut needed[k], true) {
            todo.extend(units[k].calls.iter().map(|(callee, _)| *callee));
        }
    }
    order.retain(|k| needed[*k]);
    if whole && order.len() > MAX_FUNCS {
        return Err(Diag::new(Span { start: program.at.start, end: program.at.end }, format!("这个程序连同引入的一共用到 {} 个函数，最多 {MAX_FUNCS} 个", order.len())).hint("引入一个函数，它一路调用下去的那些也都算；泛型函数每用到一种类型算一个。少引入几个，或者把只用一次的函数的内容直接写到调用的地方"));
    }
    // 总表里的第几个，排好以后是第几个。
    let mut index = vec![0u32; n];
    order.iter().enumerate().for_each(|(core, k)| index[*k] = core as u32);
    renumber_block(&mut program.body, 0, &index);
    let mut units: Vec<Option<Unit>> = units.into_iter().map(Some).collect();
    for k in order {
        let Some(unit) = units[k].take() else { continue };
        let sig = &sigs[k];
        if let Some(span) = unit.buffer.filter(|_| !buffers) {
            return Err(probes_only(span));
        }
        // 调用自己的函数也只有探针里能有（`buffers` 说的就是“这是探针，或者单独查的模块”）。
        if sig.recur.is_some() && !buffers {
            return Err(recursion_probes_only(sig.span));
        }
        let mut body = unit.body;
        renumber_block(&mut body, program.locals.len() as LocalId, &index);
        let outside = sig.axiom;
        // 次数用完以后交出的值是写死的：里面没有变量，也没有调用，编号不用改。
        let recur = sig.recur.zip(unit.otherwise).map(|((depth, calls), otherwise)| ir::Recur { depth, calls, otherwise });
        program.funcs.push(ir::Function { name: sig.listed(names), at: at(sig.span), locals: unit.locals.len() as u32, params: sig.params.len() as u32, ret: sig.ret.clone(), contract: sig.contract.clone(), outside, recur, body });
        program.locals.extend(unit.locals);
    }
    retype(&mut program, names)?;
    match expand::check(&program) {
        Ok(_) => Ok(program),
        Err((k, p)) => {
            let at = k.and_then(|k| program.funcs.get(k)).map_or(program.at, |f| f.at);
            Err(Diag::new(Span { start: at.start, end: at.end }, p.msg).hint(p.hint))
        }
    }
}

/// 程序用到的那几个自己定义的类型排成类型表，程序里提到它们的地方都换成表里的那一个。
///
/// 查的时候每个定义的编号是“读进来的所有文件里排第几”；程序包里只带用到的，编号从 0 数起。
/// 排的先后只看接好以后的程序：照头一回出现的先后（返回类型、变量、各个函数的返回类型、一个个表达式），
/// 被提到的排在提到它的前面。所以类型写在哪个文件里、先写哪个，打出来的包都一样。
/// `names` 是每个定义在核心表示里的叫法（模块里的带着模块名），照查的时候的编号排。
fn retype(program: &mut ir::Program, names: &[String]) -> R<()> {
    let mut index: Vec<Option<u32>> = vec![None; names.len()];
    let mut order: Vec<Arc<TypeDef>> = Vec::new();
    gather(&program.ret, &mut index, &mut order);
    program.locals.iter().for_each(|l| gather(&l.ty, &mut index, &mut order));
    program.funcs.iter().for_each(|f| gather(&f.ret, &mut index, &mut order));
    walk::exprs(program, &mut |e| gather(&e.ty, &mut index, &mut order));
    if order.is_empty() {
        return Ok(());
    }
    let whole = Span { start: program.at.start, end: program.at.end };
    if order.len() > MAX_TYPES {
        return Err(Diag::new(whole, format!("这个程序连同引入的一共用到 {} 个自己定义的类型，最多 {MAX_TYPES} 个", order.len())).hint("引入一个类型，它的成员里提到的那些也都算。只在一处用到的类型，拆成元组直接写在那里"));
    }
    let mut fresh: Vec<Arc<TypeDef>> = Vec::new();
    for (id, old) in order.iter().enumerate() {
        let name = names.get(old.id() as usize).map_or(old.name(), String::as_str);
        // 它提到的都排在它前面，已经换好了。
        let def = old.renumbered(id as u32, name, |t| swap(t, &index, &fresh)).map_err(|_| Diag::new(whole, format!("类型 `{}` 排不进类型表", old.name())))?;
        fresh.push(Arc::new(def));
    }
    let to = |t: &Ty| swap(t, &index, &fresh);
    program.ret = to(&program.ret);
    program.locals.iter_mut().for_each(|l| l.ty = to(&l.ty));
    for f in &mut program.funcs {
        f.ret = to(&f.ret);
        retype_block(&mut f.body, &to);
        if let Some(recur) = &mut f.recur {
            retype_expr(&mut recur.otherwise, &to);
        }
    }
    retype_block(&mut program.body, &to);
    program.types = fresh;
    Ok(())
}

/// 这个类型里提到的自己定义的类型，还没排上的排上：它的成员提到的在前，它自己在后。
fn gather(t: &Ty, index: &mut [Option<u32>], order: &mut Vec<Arc<TypeDef>>) {
    match t {
        Ty::Def(def) => {
            let Some(None) = index.get(def.id() as usize) else { return };
            for field in def.variants().iter().flat_map(|v| &v.fields) {
                gather(field, index, order);
            }
            index[def.id() as usize] = Some(order.len() as u32);
            order.push(def.clone());
        }
        Ty::Option(t) | Ty::Seq(t) | Ty::Array(t, _) => gather(t, index, order),
        Ty::Result(t, e) => {
            gather(t, index, order);
            gather(e, index, order);
        }
        Ty::Tuple(items) => items.iter().for_each(|t| gather(t, index, order)),
        Ty::Int | Ty::Bool | Ty::Str | Ty::Unit | Ty::Never | Ty::Finding | Ty::Outcome | Ty::Change | Ty::FsError | Ty::Listener | Ty::Proc | Ty::Byte | Ty::Param(_) => {}
    }
}

/// 同一个类型，里面提到的自己定义的类型换上核心表示里的叫法。只给印名字用。
fn renamed(t: &Ty, names: &[String]) -> Ty {
    match t {
        Ty::Def(def) => match names.get(def.id() as usize).map(|name| def.renumbered(def.id(), name, Ty::clone)) {
            Some(Ok(named)) => Ty::def(named),
            _ => t.clone(),
        },
        Ty::Option(t) => Ty::option(renamed(t, names)),
        Ty::Seq(t) => Ty::seq(renamed(t, names)),
        Ty::Array(t, max) => Ty::array(renamed(t, names), *max),
        Ty::Result(t, e) => Ty::result(renamed(t, names), renamed(e, names)),
        Ty::Tuple(items) => Ty::Tuple(items.iter().map(|t| renamed(t, names)).collect()),
        Ty::Int | Ty::Bool | Ty::Str | Ty::Unit | Ty::Never | Ty::Finding | Ty::Outcome | Ty::Change | Ty::FsError | Ty::Listener | Ty::Proc | Ty::Byte | Ty::Param(_) => t.clone(),
    }
}

/// 同一个类型，里面提到的定义换成类型表里的那一个。
fn swap(t: &Ty, index: &[Option<u32>], fresh: &[Arc<TypeDef>]) -> Ty {
    match t {
        Ty::Def(def) => match index.get(def.id() as usize).copied().flatten().and_then(|i| fresh.get(i as usize)) {
            Some(listed) => Ty::Def(listed.clone()),
            None => t.clone(),
        },
        Ty::Option(t) => Ty::option(swap(t, index, fresh)),
        Ty::Seq(t) => Ty::seq(swap(t, index, fresh)),
        Ty::Array(t, max) => Ty::array(swap(t, index, fresh), *max),
        Ty::Result(t, e) => Ty::result(swap(t, index, fresh), swap(e, index, fresh)),
        Ty::Tuple(items) => Ty::Tuple(items.iter().map(|t| swap(t, index, fresh)).collect()),
        Ty::Int | Ty::Bool | Ty::Str | Ty::Unit | Ty::Never | Ty::Finding | Ty::Outcome | Ty::Change | Ty::FsError | Ty::Listener | Ty::Proc | Ty::Byte | Ty::Param(_) => t.clone(),
    }
}

fn retype_block(b: &mut ir::Block, to: &dyn Fn(&Ty) -> Ty) {
    for s in &mut b.stmts {
        match s {
            ir::Stmt::Let { init, else_, .. } => {
                retype_expr(init, to);
                if let Some(b) = else_ {
                    retype_block(b, to);
                }
            }
            ir::Stmt::For { iter, body, .. } => {
                match iter {
                    ir::Iter::Range(lo, hi) => {
                        retype_expr(lo, to);
                        retype_expr(hi, to);
                    }
                    ir::Iter::Each(e) => retype_expr(e, to),
                }
                retype_block(body, to);
            }
            ir::Stmt::Assign { value, .. } | ir::Stmt::Push { value, .. } => retype_expr(value, to),
            ir::Stmt::Put { index, value, .. } => {
                retype_expr(index, to);
                retype_expr(value, to);
            }
            ir::Stmt::Expr(e) => retype_expr(e, to),
        }
    }
    if let Some(tail) = &mut b.tail {
        retype_expr(tail, to);
    }
    b.ty = to(&b.ty);
}

fn retype_expr(e: &mut ir::Expr, to: &dyn Fn(&Ty) -> Ty) {
    e.ty = to(&e.ty);
    match &mut e.kind {
        ir::ExprKind::Int(_) | ir::ExprKind::Str(_) | ir::ExprKind::Bool(_) | ir::ExprKind::Break | ir::ExprKind::Continue | ir::ExprKind::Local(_) | ir::ExprKind::Lend(_) => {}
        ir::ExprKind::Invoke(_, items) | ir::ExprKind::Call(_, items) | ir::ExprKind::Make(_, items) | ir::ExprKind::Tuple(items) | ir::ExprKind::Array(items) => items.iter_mut().for_each(|i| retype_expr(i, to)),
        ir::ExprKind::Index(_, inner) | ir::ExprKind::Field(inner, _) | ir::ExprKind::Unary(_, inner) | ir::ExprKind::Return(inner) => retype_expr(inner, to),
        ir::ExprKind::Binary(_, a, b) => {
            retype_expr(a, to);
            retype_expr(b, to);
        }
        ir::ExprKind::Block(b) => retype_block(b, to),
        ir::ExprKind::If(cond, then, other) => {
            retype_expr(cond, to);
            retype_block(then, to);
            if let Some(o) = other {
                retype_expr(o, to);
            }
        }
        ir::ExprKind::Match(subject, arms) => {
            retype_expr(subject, to);
            for arm in arms {
                if let Some(g) = &mut arm.guard {
                    retype_expr(g, to);
                }
                retype_expr(&mut arm.body, to);
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum State {
    New,
    /// 正在看它调用了谁。
    Open,
    Done,
}

/// 先排它调用的，再排它自己。走回到一个还没排完的函数，就是递归。
/// 写明了最深几层、最多几次的函数（`Sig::recur`）调用自己不算：它照旧排在它调用的别的函数后面。
/// 最多走到读进来的函数个数那么深：十七个文件、每个 [`MAX_FUNCS`] 个，每层只占几十个字节。
fn visit(k: usize, edges: &[Vec<(usize, Span)>], sigs: &[Sig], state: &mut [State], order: &mut Vec<usize>) -> R<()> {
    if state[k] != State::New {
        return Ok(());
    }
    state[k] = State::Open;
    for (callee, span) in &edges[k] {
        if *callee == k && sigs[k].recur.is_some() {
            continue;
        }
        if state[*callee] == State::Open {
            if *callee == k {
                return Err(Diag::new(*span, format!("函数 `{}` 调用了自己，却没有写明最深几层、最多几次", sigs[k].title())).hint(format!("{RECUR_SHAPE}。不写这两样，就算不出它一定会停、最多花多少步。只有探针里能这样写；检查和修复里改成 for 循环，圈数写明上界")));
            }
            let msg = format!("函数 `{}` 绕了一圈又调用了自己（经过 `{}`）", sigs[*callee].title(), sigs[k].title());
            return Err(Diag::new(*span, msg).hint("Wye 里的递归只有一种：一个函数自己调用自己，写明最深几层、最多几次。几个函数绕着圈互相调用不行：把它们合成一个函数（多一个参数说现在做的是哪一件事），或者改成 for 循环"));
        }
        visit(*callee, edges, sigs, state, order)?;
    }
    state[k] = State::Done;
    order.push(k);
    Ok(())
}

fn renumber_block(b: &mut ir::Block, base: LocalId, index: &[u32]) {
    for s in &mut b.stmts {
        match s {
            ir::Stmt::Let { pat, init, else_ } => {
                renumber_pat(pat, base);
                renumber(init, base, index);
                if let Some(b) = else_ {
                    renumber_block(b, base, index);
                }
            }
            ir::Stmt::For { pat, iter, body, .. } => {
                renumber_pat(pat, base);
                match iter {
                    ir::Iter::Range(lo, hi) => {
                        renumber(lo, base, index);
                        renumber(hi, base, index);
                    }
                    ir::Iter::Each(e) => renumber(e, base, index),
                }
                renumber_block(body, base, index);
            }
            ir::Stmt::Assign { local, value } | ir::Stmt::Push { local, value } => {
                *local += base;
                renumber(value, base, index);
            }
            ir::Stmt::Put { local, index: at, value } => {
                *local += base;
                renumber(at, base, index);
                renumber(value, base, index);
            }
            ir::Stmt::Expr(e) => renumber(e, base, index),
        }
    }
    if let Some(tail) = &mut b.tail {
        renumber(tail, base, index);
    }
}

fn renumber(e: &mut ir::Expr, base: LocalId, index: &[u32]) {
    match &mut e.kind {
        ir::ExprKind::Int(_) | ir::ExprKind::Str(_) | ir::ExprKind::Bool(_) | ir::ExprKind::Break | ir::ExprKind::Continue => {}
        ir::ExprKind::Local(id) | ir::ExprKind::Lend(id) => *id += base,
        ir::ExprKind::Invoke(k, args) => {
            *k = index[*k as usize];
            args.iter_mut().for_each(|a| renumber(a, base, index));
        }
        ir::ExprKind::Call(_, items) | ir::ExprKind::Make(_, items) | ir::ExprKind::Tuple(items) | ir::ExprKind::Array(items) => items.iter_mut().for_each(|i| renumber(i, base, index)),
        ir::ExprKind::Index(id, inner) => {
            *id += base;
            renumber(inner, base, index);
        }
        ir::ExprKind::Field(inner, _) | ir::ExprKind::Unary(_, inner) | ir::ExprKind::Return(inner) => renumber(inner, base, index),
        ir::ExprKind::Binary(_, a, b) => {
            renumber(a, base, index);
            renumber(b, base, index);
        }
        ir::ExprKind::Block(b) => renumber_block(b, base, index),
        ir::ExprKind::If(cond, then, other) => {
            renumber(cond, base, index);
            renumber_block(then, base, index);
            if let Some(o) = other {
                renumber(o, base, index);
            }
        }
        ir::ExprKind::Match(subject, arms) => {
            renumber(subject, base, index);
            for arm in arms {
                renumber_pat(&mut arm.pat, base);
                if let Some(g) = &mut arm.guard {
                    renumber(g, base, index);
                }
                renumber(&mut arm.body, base, index);
            }
        }
    }
}

fn renumber_pat(p: &mut ir::Pat, base: LocalId) {
    match p {
        ir::Pat::Wild | ir::Pat::Int(_) | ir::Pat::Str(_) | ir::Pat::Bool(_) => {}
        ir::Pat::Bind(id) => *id += base,
        ir::Pat::Variant(_, subs) | ir::Pat::Tuple(subs) | ir::Pat::Or(subs) => subs.iter_mut().for_each(|s| renumber_pat(s, base)),
    }
}

/// 探针：参数就是最前面的几个变量，最后给出的是一份数据。
fn probe(cx: &mut Cx, c: &ast::Check, ret: Ty) -> R<ir::Program> {
    if !ret.is_data() {
        return Err(Diag::new(c.ret.span, format!("探针交不出 {ret}")).hint("探针还的是数据：Int、Bool、Str，和由它们拼成的 Option、Result、元组、自己定义的类型"));
    }
    if let Some(extra) = c.params.get(MAX_PARAMS) {
        return Err(Diag::new(extra.name.span, format!("探针最多 {MAX_PARAMS} 个参数")));
    }
    let outs = c.params.iter().filter(|p| p.out.is_some()).count();
    if outs == c.params.len() {
        return Err(Diag::new(c.params.first().map_or(c.name.span, |p| p.name.span), "探针至少要收一段文字").hint("先写收的文字，再写往里写的缓冲区：probe lex(src: Str max 64K, out: &mut [Byte; max 1M]) -> 类型"));
    }
    if let Some(extra) = c.params.iter().filter(|p| p.out.is_some()).nth(MAX_OUTS) {
        return Err(Diag::new(extra.name.span, format!("一个探针最多往 {MAX_OUTS} 个缓冲区里写")));
    }
    cx.scopes.push(Vec::new());
    for (i, p) in c.params.iter().enumerate() {
        if c.params[..i].iter().any(|q| q.name.name == p.name.name) {
            return Err(Diag::new(p.name.span, format!("参数 `{}` 写了两次", p.name.name)));
        }
        let Some((_, ty)) = &p.out else {
            if i > 0 && c.params[i - 1].out.is_some() {
                return Err(Diag::new(p.name.span, "收的文字要写在缓冲区前面").hint("探针的参数先是收的文字，再是往里写的缓冲区"));
            }
            cx.declare(&p.name, &Ty::Str, false);
            continue;
        };
        let ast::TypeKind::Array { item, max } = &ty.kind else { return Err(Diag::new(ty.span, "&mut 后面只能是缓冲区的类型")) };
        let ty = cx.buffer_type(ty, item, max)?;
        let id = cx.declare(&p.name, &ty, true);
        cx.vars[id as usize].lent = true;
    }
    cx.ret = ret.clone();
    let body = cx.block(&c.body, Some(&ret))?;
    if body.ty != Ty::Never && body.ty != ret {
        let end = c.body.span.end;
        let span = c.body.tail.as_ref().map_or(Span { start: end.saturating_sub(1), end }, |e| value_span(e));
        let got = if body.ty == Ty::Unit { "什么都没有".to_string() } else { format!("是 {}", body.ty) };
        return Err(Diag::new(span, format!("探针最后要给出一个 {ret}，这里{got}")).hint("最后一行写上要交出去的值，不带分号"));
    }
    cx.buffer = None;
    let locals = cx.finish()?;
    Ok(ir::Program { name: c.name.name.clone(), at: at(c.name.span), params: c.params.iter().filter(|p| p.out.is_none()).map(|p| p.max).collect(), outs: outs as u32, ret, contract: contract(&c.contract), types: Vec::new(), locals, funcs: Vec::new(), body, proofs: Vec::new(), moving: false, invariants: Vec::new() })
}

/// 契约照抄进核心表示。守不守得住是后面几层的事。
fn contract(clauses: &[ast::Clause]) -> ir::Contract {
    let mut out = ir::Contract::default();
    for clause in clauses {
        match &clause.kind {
            ClauseKind::Reads(paths) | ClauseKind::Stats(paths) => {
                let list = if matches!(clause.kind, ClauseKind::Reads(_)) { &mut out.reads } else { &mut out.stats };
                list.extend(paths.iter().map(|p| ir::Grant { path: p.value.clone(), at: at(p.span) }));
            }
            ClauseKind::Tightens(paths) => out.tightens.extend(paths.iter().map(|p| ir::Grant { path: p.value.clone(), at: at(p.span) })),
            ClauseKind::Demotes(paths) => out.demotes.extend(paths.iter().map(|p| ir::Grant { path: p.value.clone(), at: at(p.span) })),
            ClauseKind::Sees(facts) => {
                for fact in facts {
                    let slot = if fact.name == "ports" { &mut out.ports } else { &mut out.procs };
                    slot.get_or_insert(at(fact.span));
                }
            }
            ClauseKind::Budget(items) => {
                for item in items {
                    let limit = Some(ir::Limit { value: item.value, at: at(item.span) });
                    match item.kind {
                        ast::BudgetKind::Steps => out.steps = limit,
                        ast::BudgetKind::Bytes => out.bytes = limit,
                    }
                }
            }
            ClauseKind::Total => out.total = true,
        }
    }
    out
}

/// 一个变量在源文件里的位置和被读了几次。和 `Cx::locals` 一一对应。
struct Var {
    span: Span,
    uses: u32,
    /// 是别人的缓冲区：函数借来的，或者探针往里写的。往里放就是交出去，算用过。
    lent: bool,
}

struct Cx<'a> {
    locals: Vec<ir::Local>,
    vars: Vec<Var>,
    /// 一层花括号一层；后声明的同名变量盖住先声明的。
    scopes: Vec<Vec<(String, LocalId)>>,
    /// 现在在几层 for 里面。
    loops: u32,
    /// 查模式有没有写全，整个程序一共还能花多少步。
    fuel: u32,
    /// `return` 后面要的类型。
    ret: Ty,
    /// 要查的是一项修复：只有它里面能动手、能给出修复的结论。
    fix: bool,
    /// 要查的是一个探针，或者是单独查一个模块：它自己的文件里能有缓冲区。
    probe: bool,
    /// 现在查的这一段里头一个缓冲区是在哪里声明的。
    buffer: Option<Span>,
    /// 总表：程序自己定义的函数排在最前面，后面是读进来的各个模块里的。
    ///
    /// 再后面是泛型函数照着用到的类型出的各份（`Sig::of`），用到一种添一个。
    sigs: Vec<Sig>,
    /// 写出来的每个函数（总表最前面的那些，一一对应）：它的语法树，和它是第几个文件里的。
    defs: Vec<(&'a ast::FnDef, usize)>,
    /// 现在查的这个函数的类型参数各是什么。查泛型函数的定义时是它自己（`Ty::Param`），
    /// 照着某几种类型出一份时是那几种类型，别的时候是空的。
    bound: Vec<(u8, Ty)>,
    /// 现在查的是泛型函数的定义：里面调用别的泛型函数时只记下调用了谁，不出新的一份。
    open: bool,
    /// 现在查的是泛型函数的定义的话：哪几个类型参数写了 `: Eq`，它们的值可以用 `==`、`!=` 比。
    comparable: Vec<u8>,
    /// 上面那几个里，函数体里真的比过的（或者交给了别的函数里写着 `Eq` 的类型参数的）。写了约束却用不到的要报。
    compared: Vec<u8>,
    /// 每个文件里看得见的函数：它自己定义的，加上引入的。
    files: Vec<Vec<Visible>>,
    /// 现在查的是第几个文件。
    file: usize,
    /// 读进来的模块的名字。只用来把报错说清楚。
    modules: Vec<String>,
    /// 现在查的这一段调用了哪些函数（总表里的第几个），各是在哪里调用的。
    calls: Vec<(usize, Span)>,
    /// 现在查的是函数的话，它有几个参数（最前面的几个变量）。
    params: usize,
    /// 现在查的是函数的话，它是总表里的第几个：认“调用自己”用的。
    me: Option<usize>,
    /// 现在查的这个函数里有没有调用自己的地方。
    recursed: bool,
    /// 写出来的每个类型（各个文件的排在一起）：它的语法树，和它是第几个文件里的。
    tdecls: Vec<(&'a ast::TypeDef, usize)>,
    /// 和上面一一对应：查完的定义。定义里的编号是查的先后（被提到的在前），接成程序的时候再换（`retype`）。
    tdefs: Vec<Option<Arc<TypeDef>>>,
    /// 照定义里的编号排：每个定义在核心表示里的叫法（模块里的带着模块名）。
    tnames: Vec<String>,
    /// 每个文件里看得见的类型：它自己定义的，加上引入的。
    tfiles: Vec<Vec<SeenType>>,
    /// 每个文件是哪个模块；程序自己没有名字。
    owners: Vec<Option<String>>,
}

/// 一个文件里看得见的一个类型。
struct SeenType {
    name: String,
    /// 写出来的所有类型里的第几个（`Cx::tdecls`）。
    g: usize,
    /// 引入进来的：`use` 里那个名字的位置。自己定义的没有。
    imported: Option<Span>,
    /// 这个文件里有没有哪里提到它。查类型的写法时手里只有 `&self`，所以是 `Cell`。
    used: Cell<bool>,
}

/// 一个函数的名字、参数和交出来的类型。
struct Sig {
    name: String,
    /// 它是哪个模块里的；程序自己定义的没有。
    module: Option<String>,
    /// 名字在源文件里的位置。
    span: Span,
    params: Vec<(String, Ty)>,
    ret: Ty,
    /// 它自己的契约，写了才有。
    contract: Option<ir::FnContract>,
    /// 泛型函数的类型参数，每个是一个大写字母。不是泛型函数就是空的。
    generics: Vec<u8>,
    /// 和 `generics` 一一对应：这个类型参数写没写 `: Eq`。
    eq: Vec<bool>,
    /// 这是泛型函数照着某几种类型出的一份：它的定义是总表里的第几个，类型参数各是什么。
    of: Option<(usize, Vec<Ty>)>,
    /// 最先用到这一份的那一处调用。
    asked: Option<Span>,
    /// 这是一条公理：调用一次记多少步，交出来的文字最长多少。
    axiom: Option<ir::Outside>,
    /// 它会调用自己：深度是第几个参数，从外面调用一次函数体最多走几遍。
    recur: Option<(u32, u64)>,
}

impl Sig {
    /// 核心表示和报错里的叫法：模块里的带着模块名；泛型函数照着类型出的那一份带着是哪几种类型。
    fn title(&self) -> String {
        self.titled(&Ty::to_string)
    }

    /// 同上，类型照核心表示里的叫法写（模块里定义的带着模块名）：进核心表示的名字用这个，
    /// 两个模块里同名的类型出的两份就不会叫成一样。`names` 是每个定义的叫法，照查的时候的编号排。
    fn listed(&self, names: &[String]) -> String {
        self.titled(&|t| renamed(t, names).to_string())
    }

    fn titled(&self, show: &dyn Fn(&Ty) -> String) -> String {
        let base = match &self.module {
            Some(module) => format!("{module}::{}", self.name),
            None => self.name.clone(),
        };
        match &self.of {
            Some((_, types)) => format!("{base}<{}>", types.iter().map(show).collect::<Vec<_>>().join(", ")),
            None => base,
        }
    }

    fn usage(&self, imported: bool) -> String {
        let params: Vec<String> = self.params.iter().map(|(n, t)| format!("{n}: {}", param_ty(t))).collect();
        let from = match (&self.module, imported) {
            (Some(module), true) => format!("它是从模块 {module} 引入的"),
            _ => "它是在这个文件里定义的".to_string(),
        };
        format!("写法：{}({})，{from}", self.name, params.join(", "))
    }
}

/// 一个文件里看得见的一个函数。
struct Visible {
    name: String,
    /// 总表里的第几个。
    k: usize,
    /// 引入进来的：`use` 里那个名字的位置。自己定义的没有。
    imported: Option<Span>,
    used: bool,
}

/// 查完的一个函数。变量的编号是它自己从 0 数的，调用的函数是总表里的第几个；接到程序上时再改。
struct Unit {
    locals: Vec<ir::Local>,
    body: ir::Block,
    calls: Vec<(usize, Span)>,
    /// 它里面头一个缓冲区是在哪里声明的。没有就是 `None`。
    buffer: Option<Span>,
    /// 调用自己的函数：次数用完以后交出的值。
    otherwise: Option<ir::Expr>,
}

fn at(span: Span) -> At {
    At { start: span.start, end: span.end }
}

fn upper(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_uppercase())
}

fn join(segs: &[ast::Ident]) -> String {
    segs.iter().map(|s| s.name.as_str()).collect::<Vec<_>>().join("::")
}

fn span_of(segs: &[ast::Ident], fallback: Span) -> Span {
    match (segs.first(), segs.last()) {
        (Some(a), Some(b)) => a.span.to(b.span),
        _ => fallback,
    }
}

/// 一个表达式的“值”写在哪里：块的话是它最后那个表达式。报类型不对时指在这里。
fn value_span(e: &ast::Expr) -> Span {
    match &e.kind {
        ExprKind::Block(b) => b.tail.as_ref().map_or(b.span, |t| value_span(t)),
        _ => e.span,
    }
}

fn same(got: &Ty, want: &Ty, span: Span, what: &str) -> R<()> {
    if got == want {
        return Ok(());
    }
    let d = Diag::new(span, format!("{what}要的是 {want}，这里是 {got}"));
    Err(match (want, got) {
        // 两个文件里各定义了一个同名的类型：名字一样，印出来看不出差别，要说一声。
        (Ty::Def(a), Ty::Def(b)) if a.name() == b.name() => d.hint(format!("这是两个文件里各自定义的 `{}`，名字一样，不是同一个类型。只在一个模块里定义它，别的文件都从那里引入", a.name())),
        (Ty::Int, Ty::Str) => d.hint("文字要先变成数字：.parse_int() 给出 Option<Int>"),
        (Ty::Str, Ty::Int) => d.hint("这里要的是文字，写成带引号的字符串"),
        (_, Ty::Option(inner)) if **inner == *want => d.hint("这个值可能没有，先拆开：let Some(x) = … else { … };"),
        (_, Ty::Result(ok, _)) if **ok == *want => d.hint("这一步可能失败，先拆开：let Ok(x) = … else { … };"),
        (Ty::Array(a, _), Ty::Array(b, _)) if a == b => d.hint("最多几个成员是数组类型的一部分。直接写出来的数组，有几个成员 max 就是几；收来的数组，max 就是 .collect(max: N) 里的 N"),
        (Ty::Param(_), _) => d.hint(format!("{want} 是哪一种数据要到调用的地方才知道，函数里造不出这样一个值：只能把收到的那个交出去")),
        (_, Ty::Param(_)) => d.hint(OPAQUE),
        _ => d,
    })
}

/// 两条分支的类型合成一个：会离开的那一条不算。
fn merge(a: &Ty, b: &Ty) -> Option<Ty> {
    match (a, b) {
        (Ty::Never, other) | (other, Ty::Never) => Some(other.clone()),
        _ if a == b => Some(a.clone()),
        _ => None,
    }
}

fn int(value: u64, negative: bool, span: Span) -> R<i64> {
    let out = if negative { 0i64.checked_sub_unsigned(value) } else { i64::try_from(value).ok() };
    out.ok_or_else(|| Diag::new(span, "这个数字超出了 Int 的范围").hint("Int 是 64 位有符号整数，最大 9223372036854775807"))
}

fn unreachable(span: Span) -> Diag {
    Diag::new(span, "这里永远走不到").hint("前面那一句已经离开了（return、break 或 continue）；把走不到的部分删掉")
}

/// 算出了一个值却没有用。
fn dropped(span: Span, ty: &Ty) -> Diag {
    let hint = match ty {
        Ty::Finding => "要用它结束检查，就写 return …;",
        Ty::Outcome => "要用它结束修复，就写 return …;",
        Ty::Change => "回执是一处已经做了的改动，要交代它：留下写 Outcome::done(回执, \"说明\")，改回去写 Outcome::reverted(回执, \"说明\")",
        Ty::Result(..) => "这一步可能失败，结果必须处理：let Ok(x) = … else { … };",
        Ty::Option(_) => "这个值可能没有，要处理：let Some(x) = … else { … };",
        _ => "用不上就删掉这一句；要用就用 let 接住",
    };
    Diag::new(span, format!("这里算出了一个 {ty}，却没有用它")).hint(hint)
}

/// 回执、结论不能放进元组。
fn in_tuple(span: Span, ty: &Ty) -> Diag {
    let what = once_name(ty);
    Diag::new(span, format!("{what}不能放进元组")).hint(format!("{what}要恰好交代一次，只能一份一份地拿在变量里。手里有两份回执，用 a.with(b) 并成一份"))
}

fn no_such_variant(name: &str, span: Span) -> Diag {
    Diag::new(span, format!("不认识 `{name}`")).hint("大写开头的名字是变体。自带的变体：Some(x)、None、Ok(x)、Err(e)、FsError::NotFound、FsError::Denied、FsError::TooBig、FsError::NotFile、FsError::Other。自己定义的 enum，变体写成 类型名::变体名")
}

fn pat_mismatch(span: Span, ty: &Ty, what: &str) -> Diag {
    let d = Diag::new(span, format!("这里的值是 {ty}，模式却是{what}"));
    match ty {
        Ty::Option(_) => d.hint("Option 的模式是 Some(x) 和 None"),
        Ty::Result(..) => d.hint("Result 的模式是 Ok(x) 和 Err(e)"),
        Ty::Tuple(items) => d.hint(format!("元组的模式要把 {} 个成员都写出来，用不上的写 `_`", items.len())),
        Ty::Array(..) => d.hint("数组不能用模式拆开。用变量名接住，再按下标取：parts[0]"),
        Ty::Finding | Ty::Listener | Ty::Proc | Ty::Byte | Ty::Seq(_) => d.hint("这种值拆不开，只能用变量名或 `_` 接住"),
        Ty::Outcome | Ty::Change => d.hint("这种值拆不开，只能用变量名接住"),
        Ty::Param(_) => d.hint(format!("{OPAQUE}。只能用变量名或 `_` 接住")),
        Ty::Def(def) if def.record() => d.hint(format!("{} 的模式要把每个成员都写出来，用不上的写 `_`：{}", def.name(), record_usage(def))),
        Ty::Def(def) => d.hint(format!("{} 的模式：{}", def.name(), variants_usage(def))),
        _ => d,
    }
}

impl<'a> Cx<'a> {
    // ── 名字 ────────────────────────────────────────────────

    fn lookup(&self, name: &str) -> Option<LocalId> {
        self.scopes.iter().rev().find_map(|scope| scope.iter().rev().find(|(n, _)| n == name).map(|(_, id)| *id))
    }

    fn declare(&mut self, id: &ast::Ident, ty: &Ty, mutable: bool) -> LocalId {
        let n = self.locals.len() as LocalId;
        self.locals.push(ir::Local { name: id.name.clone(), ty: ty.clone(), mutable });
        self.vars.push(Var { span: id.span, uses: 0, lent: false });
        if let Some(scope) = self.scopes.last_mut() {
            scope.push((id.name.clone(), n));
        }
        n
    }

    fn no_such_var(&self, id: &ast::Ident) -> Diag {
        let d = Diag::new(id.span, format!("没有 `{}` 这个变量", id.name));
        if self.locals.iter().any(|l| l.name == id.name) {
            d.hint("同名的变量是在别的花括号里声明的，出了那对花括号就没有了。把 let 挪到外面来")
        } else {
            d.hint("变量要先用 let 声明")
        }
    }

    /// 这个函数在这里能不能用：动手的和修复的结论只有修复里能用，检查的结论修复里不能用。
    fn usable(&self, f: Func, span: Span) -> R<()> {
        if f.fix_only() && !self.fix {
            let hint = if f.acts() {
                "检查是只读的，探针和函数什么都不碰。要改东西，另写一项修复：fix 名字() -> Outcome tightens \"/路径\" budget steps N total { … }"
            } else {
                "Outcome 是修复（fix）的结论。检查的结论是 Finding::pass()、Finding::hit(\"说明\")、Finding::skipped(\"说明\")"
            };
            return Err(Diag::new(span, format!("只有修复里能用 `{}`", f.name())).hint(hint));
        }
        if self.fix && f.concludes() && !f.fix_only() {
            return Err(Diag::new(span, format!("修复里不能用 `{}`", f.name())).hint(format!("Finding 是检查的结论。{OUTCOMES}")));
        }
        Ok(())
    }

    /// 这里能调用的函数，列给人看。
    fn callable(&self) -> String {
        if self.fix {
            format!("{}；修复里另有：{}", callable(), stdlib::fix_functions().join("、"))
        } else {
            callable()
        }
    }

    fn no_such_fn(&self, callee: &[ast::Ident], span: Span) -> Diag {
        let name = join(callee);
        let who = if self.fix { "修复" } else { "检查" };
        let [single] = callee else {
            let space = callee.first().map_or("", |s| s.name.as_str());
            let last = callee.last().map_or("", |s| s.name.as_str());
            let why = match (space, last) {
                ("net" | "http" | "https" | "tcp" | "udp" | "socket" | "dns" | "url" | "curl" | "web", _) => format!("：{who}不能联网"),
                ("cmd" | "exec" | "process" | "os" | "shell" | "sh" | "command" | "sys" | "proc" | "system", _) => format!("：{who}不能执行命令"),
                ("env", _) => format!("：{who}看不到环境变量"),
                ("fs" | "file" | "io", "write" | "append" | "remove" | "delete" | "create" | "rename" | "chmod" | "chown" | "mkdir" | "truncate" | "copy") if self.fix => "：修复能做的动作只有 fs::tighten（去掉一个文件的“其他用户可写”）和 fs::demote（去掉一个文件的 SUID、SGID 位）".to_string(),
                ("fs" | "file" | "io", "write" | "append" | "remove" | "delete" | "create" | "rename" | "chmod" | "chown" | "mkdir" | "truncate" | "copy") => "：检查不能改动任何文件".to_string(),
                _ => String::new(),
            };
            if let ([module, func], true) = (callee, self.modules.iter().any(|m| m == space)) {
                return Diag::new(span, format!("`{}` 是模块：它的函数要先引入，再直接用名字调用", module.name)).hint(format!("在文件的最前面写 use {}::{{{}}}; 调用的地方写 {}(…)", module.name, func.name, func.name));
            }
            let all = stdlib::functions().into_iter().chain(if self.fix { stdlib::fix_functions() } else { Vec::new() });
            let same_space: Vec<&str> = all.filter(|f| f.split("::").next() == Some(space)).collect();
            let d = Diag::new(span, format!("标准库里没有 `{name}`{why}"));
            return if why.is_empty() && !same_space.is_empty() { d.hint(format!("{space} 里有：{}", same_space.join("、"))) } else { d.hint(self.callable()) };
        };
        if self.lookup(&single.name).is_some() {
            return Diag::new(span, format!("`{name}` 是变量，不能当函数调用"));
        }
        // 读进来的哪个模块里有这个名字的函数：多半是忘了引入。
        if let Some(module) = self.sigs.iter().find(|s| s.name == name).and_then(|s| s.module.as_deref()) {
            return Diag::new(span, format!("没有 `{name}` 这个函数")).hint(format!("模块 {module} 里有一个 `{name}`，这个文件没有引入它。在文件的最前面写 use {module}::{{{name}}};"));
        }
        Diag::new(span, format!("没有 `{name}` 这个函数")).hint(format!("要自己定义的话写在 check 的外面：fn {name}(…) -> 类型 {{ … }}。标准库里{}", self.callable()))
    }

    /// 一个函数：参数是最前面的几个变量，最后给出一份数据。
    ///
    /// 泛型函数查两回：查定义的时候类型参数就是它自己，什么都不能对它做；
    /// 照着某几种类型出一份的时候（`Sig::of`），类型参数就是那几种类型，函数体照平常的办法再查一遍。
    fn function(&mut self, f: &ast::FnDef, k: usize) -> R<Unit> {
        let sig = &self.sigs[k];
        let (params, ret) = (sig.params.clone(), sig.ret.clone());
        // 公理没有函数体可查：它的变量就是那几个参数。
        if sig.axiom.is_some() {
            let locals = params.into_iter().map(|(name, ty)| ir::Local { name, ty, mutable: false }).collect();
            return Ok(Unit { locals, body: ir::Block { stmts: Vec::new(), tail: None, ty: Ty::Unit }, calls: Vec::new(), buffer: None, otherwise: None });
        }
        let recur = sig.recur;
        (self.me, self.recursed) = (Some(k), false);
        self.bound = match &sig.of {
            Some((def, types)) => self.sigs[*def].generics.iter().copied().zip(types.iter().cloned()).collect(),
            None => sig.generics.iter().map(|c| (*c, Ty::Param(*c))).collect(),
        };
        self.open = sig.of.is_none() && !sig.generics.is_empty();
        self.comparable = if self.open { sig.generics.iter().zip(&sig.eq).filter(|(_, eq)| **eq).map(|(c, _)| *c).collect() } else { Vec::new() };
        self.compared.clear();
        self.scopes.push(Vec::new());
        for (p, (_, ty)) in f.params.iter().zip(&params) {
            // 借来的缓冲区：放在可变的变量里，和自己声明的那种一样用。
            let id = self.declare(&p.name, ty, lent(ty));
            self.vars[id as usize].lent = lent(ty);
            if let Some(mark) = p.lent {
                self.buffer.get_or_insert(mark);
            }
        }
        self.params = params.len();
        self.ret = ret.clone();
        let body = self.block(&f.body, Some(&ret))?;
        if body.ty != Ty::Never && body.ty != ret {
            let end = f.body.span.end;
            let span = f.body.tail.as_ref().map_or(Span { start: end.saturating_sub(1), end }, |e| value_span(e));
            let got = if body.ty == Ty::Unit { "什么都没有".to_string() } else { format!("是 {}", body.ty) };
            let hint = if matches!(ret, Ty::Param(_)) && body.ty != Ty::Unit { format!("{ret} 是哪一种数据要到调用的地方才知道，函数里造不出这样一个值：只能把收到的那个交出去") } else { "最后一行写上要交出去的值，不带分号".to_string() };
            return Err(Diag::new(span, format!("函数 `{}` 最后要给出一个 {ret}，这里{got}", f.name.name)).hint(hint));
        }
        // 写了约束就要用到：不比它，约束只是白白让调用的地方少了几种能给的类型。
        if let Some(g) = f.generics.iter().find(|g| g.name.name.bytes().next().is_some_and(|c| self.comparable.contains(&c) && !self.compared.contains(&c))) {
            let name = &g.name.name;
            return Err(Diag::new(g.eq.unwrap_or(g.name.span), format!("类型参数 `{name}` 写了 Eq，函数里却没有比过这种值")).hint(format!("用不上就去掉 `: Eq`。写了它，调用的地方给 {name} 的只能是 Int、Str、Bool；不写，哪一种数据都行")));
        }
        let locals = self.finish()?;
        self.bound.clear();
        self.open = false;
        self.comparable.clear();
        self.me = None;
        // 写了 decreases 和 calls 就要真的调用自己：不然这两样什么都没有管住，读的人还以为它会递归。
        let otherwise = match (recur, &f.decreases, &f.calls) {
            (Some(_), Some(name), Some(_)) if !self.recursed => {
                return Err(Diag::new(name.span, format!("函数 `{}` 写了 decreases 和 calls，函数里却没有调用自己", f.name.name)).hint("不调用自己的函数不用写这两样：去掉 decreases 和 calls"));
            }
            (Some(_), _, Some(calls)) => Some(self.otherwise(calls, &ret)?),
            _ => None,
        };
        Ok(Unit { locals, body, calls: std::mem::take(&mut self.calls), buffer: self.buffer.take(), otherwise })
    }

    /// `calls N else 值` 里的那个值：写死的，类型就是函数的返回类型。查它的时候手上没有任何变量。
    fn otherwise(&mut self, calls: &ast::Calls, ret: &Ty) -> R<ir::Expr> {
        fixed(&calls.otherwise)?;
        self.scopes.push(Vec::new());
        let value = self.value(&calls.otherwise, Some(ret));
        self.scopes.clear();
        let value = value?;
        same(&value.ty, ret, value_span(&calls.otherwise), "calls … else 后面的值")?;
        if !ir::constant(&value) {
            return Err(Diag::new(calls.otherwise.span, "calls … else 后面只能是一个写死的值").hint("能写的是数字、true / false、引号里的文字，和拿它们拼成的 None、Some(0)、Err(ParseError::TooLong)、(0, 0) 这样的值"));
        }
        Ok(value)
    }

    /// 泛型函数照着这几种类型出的那一份是总表里的第几个。还没有就添上：先只有签名，函数体等 `instances` 来查。
    fn instance(&mut self, def: usize, types: Vec<Ty>, asked: Span) -> R<usize> {
        if let Some(i) = self.sigs.iter().position(|s| s.of.as_ref().is_some_and(|(d, t)| *d == def && *t == types)) {
            return Ok(i);
        }
        if self.sigs.len() - self.defs.len() >= MAX_INSTANCES {
            return Err(Diag::new(asked, format!("泛型函数照着不同的类型一共出了 {MAX_INSTANCES} 份，不能再多了")).hint("泛型函数每用到一种类型就出一份。少用几种类型"));
        }
        let (f, file) = self.defs[def];
        let module = self.sigs[def].module.clone();
        let bound = self.sigs[def].generics.iter().copied().zip(types.iter().cloned()).collect();
        // 它的签名里写的类型，照定义它的那个文件里看得见的来认，不是调用它的这个文件。
        let outer = (std::mem::replace(&mut self.bound, bound), std::mem::replace(&mut self.file, file));
        let made = signature(self, module.as_deref(), f, Some(&self.sigs[def]));
        (self.bound, self.file) = outer;
        let mut sig = made.map_err(|d| d.via(asked))?;
        sig.of = Some((def, types));
        sig.asked = Some(asked);
        self.sigs.push(sig);
        Ok(self.sigs.len() - 1)
    }

    /// 这个文件里看得见的、叫这个名字的类型。找到了就算这个文件用到了它。
    fn seen_type(&self, name: &str) -> Option<Arc<TypeDef>> {
        let seen = self.tfiles.get(self.file)?.iter().find(|s| s.name == name)?;
        seen.used.set(true);
        self.tdefs[seen.g].clone()
    }

    fn no_such_type(&self, name: &ast::Ident) -> Diag {
        let d = Diag::new(name.span, format!("没有 `{}` 这个类型", name.name));
        match self.elsewhere(&name.name) {
            Some(module) => d.hint(format!("模块 {module} 里有一个 `{0}`，这个文件没有引入它。在文件的最前面写 use {module}::{{{0}}};", name.name)),
            None => d.hint(format!("类型要先定义，写在最外层：struct {0} {{ 成员: 类型 }} 或 enum {0} {{ 变体, 变体(类型) }}", name.name)),
        }
    }

    /// 读进来的哪个模块里定义了叫这个名字的类型（不是现在查的这个文件）。
    fn elsewhere(&self, name: &str) -> Option<&str> {
        let (_, file) = self.tdecls.iter().find(|(t, file)| t.name.name == name && *file != self.file)?;
        self.owners[*file].as_deref()
    }

    /// 一个类型的定义：各种情况、各个成员是什么类型。它提到的定义都已经查完了。
    fn definition(&self, decl: &ast::TypeDef, id: u32) -> R<TypeDef> {
        let name = &decl.name.name;
        let member = |t: &ast::Type| -> R<Ty> {
            let mut letter = None;
            names_in(t, &mut |id| {
                if id.name.len() == 1 && letter.is_none() {
                    letter = Some(id);
                }
            });
            if let Some(id) = letter {
                return Err(Diag::new(id.span, format!("类型的定义里不能用类型参数 `{}`", id.name)).hint("自己定义的类型不带类型参数。写成具体的类型，比如 Int 或 Str；要装不同的值，就各定义一个类型"));
            }
            let ty = self.resolve(t)?;
            if !ty.is_data() {
                return Err(Diag::new(t.span, format!("类型的成员不能是 {ty}")).hint(match &ty {
                    _ if ty.has_array() => "数组放不进自己定义的类型。数组放在变量里，成员可以是自己定义的类型：let words: [Token; max 64] = …".to_string(),
                    Ty::Seq(_) => "一串值是边走边切出来的，存不下来。把那段文字（Str）放进去，用的时候再 .lines() 或 .split(\"…\")".to_string(),
                    _ => format!("成员{DATA}"),
                }));
            }
            Ok(ty)
        };
        let variants = match &decl.kind {
            ast::TypeDefKind::Struct(fields) => {
                if let Some(extra) = fields.get(MAX_FIELDS) {
                    return Err(Diag::new(extra.name.span, format!("一个 struct 最多 {MAX_FIELDS} 个成员")).hint("把总在一起用的几个成员另外定义成一个类型，放进来当一个成员"));
                }
                let mut tys = Vec::new();
                for (i, f) in fields.iter().enumerate() {
                    if fields[..i].iter().any(|g| g.name.name == f.name.name) {
                        return Err(Diag::new(f.name.span, format!("成员 `{}` 写了两次", f.name.name)).hint("同一个类型里的成员不能同名"));
                    }
                    tys.push(member(&f.ty)?);
                }
                vec![VariantDef { name: name.clone(), fields: tys, names: fields.iter().map(|f| f.name.name.clone()).collect() }]
            }
            ast::TypeDefKind::Enum(list) => {
                if let Some(extra) = list.get(MAX_VARIANTS) {
                    return Err(Diag::new(extra.name.span, format!("一个 enum 最多 {MAX_VARIANTS} 种情况")));
                }
                let mut out = Vec::new();
                for (i, v) in list.iter().enumerate() {
                    if list[..i].iter().any(|w| w.name.name == v.name.name) {
                        return Err(Diag::new(v.name.span, format!("`{name}::{}` 写了两次", v.name.name)).hint("同一个 enum 里的两种情况不能同名"));
                    }
                    if let Some(extra) = v.fields.get(MAX_FIELDS) {
                        return Err(Diag::new(extra.span, format!("一种情况最多带 {MAX_FIELDS} 个值")).hint("把总在一起的几个值另外定义成一个 struct，带上它"));
                    }
                    out.push(VariantDef { name: v.name.name.clone(), fields: v.fields.iter().map(&member).collect::<R<_>>()?, names: Vec::new() });
                }
                out
            }
        };
        TypeDef::new(id, name, matches!(decl.kind, ast::TypeDefKind::Struct(_)), variants).map_err(|why| match why {
            DefError::Empty => Diag::new(decl.name.span, format!("`{name}` 只有一种情况，又不带值")).hint("这样的类型只有一个值，什么都区分不了。再加一种情况，或者让它带上值"),
            DefError::TooBig => Diag::new(decl.name.span, format!("类型 `{name}` 太大了：连同它里面提到的类型一起展开，最多 {MAX_TY_NODES} 个部分、最多套 {MAX_TY_DEPTH} 层")).hint("少放几个成员，或者少套几层"),
            _ => Diag::new(decl.name.span, format!("类型 `{name}` 的定义不成样子")),
        })
    }

    /// `类型名::变体名` 指的是哪个定义的第几种情况。`at` 是整个名字的位置。
    fn own_variant(&self, segs: &[ast::Ident], at: Span) -> R<(Arc<TypeDef>, usize)> {
        match segs {
            [ty, v] => {
                let Some(def) = self.seen_type(&ty.name) else {
                    return Err(if self.elsewhere(&ty.name).is_some() { self.no_such_type(ty) } else { no_such_variant(&join(segs), at) });
                };
                if def.record() {
                    return Err(Diag::new(at, format!("`{}` 是 struct，没有 `{}` 这种情况", ty.name, v.name)).hint(format!("struct 只有一种样子，造值和拆开都写成 {}", record_usage(&def))));
                }
                match def.variants().iter().position(|x| x.name == v.name) {
                    Some(k) => Ok((def, k)),
                    None => Err(Diag::new(v.span, format!("`{}` 没有 `{}` 这种情况", ty.name, v.name)).hint(format!("{} 有：{}", ty.name, variants_usage(&def)))),
                }
            }
            [one] => Err(match self.seen_type(&one.name) {
                Some(def) if def.record() => Diag::new(at, format!("`{}` 是 struct，要连同成员一起写", one.name)).hint(format!("造值和拆开都写成 {}", record_usage(&def))),
                Some(def) => Diag::new(at, format!("`{}` 是 enum，要写明是哪一种情况", one.name)).hint(variants_usage(&def)),
                None => match self.tfiles.get(self.file).into_iter().flatten().filter_map(|s| self.tdefs[s.g].as_ref()).find(|d| !d.record() && d.variants().iter().any(|x| x.name == one.name)) {
                    Some(def) => Diag::new(at, format!("`{}` 前面要带上类型的名字", one.name)).hint(format!("写成 {}::{}", def.name(), one.name)),
                    None => no_such_variant(&one.name, at),
                },
            }),
            [module, ty, v] if self.modules.contains(&module.name) => {
                Err(Diag::new(at, format!("`{}` 是模块：它的类型要先引入，再直接用名字", module.name)).hint(format!("在文件的最前面写 use {}::{{{}}}; 用的地方写 {}::{}", module.name, ty.name, ty.name, v.name)))
            }
            _ => Err(no_such_variant(&join(segs), at)),
        }
    }

    /// 造一个自己定义的 enum 的值：`Lex::Word(t)`、`Lex::End`。
    fn make_own(&mut self, segs: &[ast::Ident], args: &[ast::Arg], span: Span) -> R<(Ty, ir::ExprKind)> {
        let (def, k) = self.own_variant(segs, span_of(segs, span))?;
        let v = &def.variants()[k];
        let title = format!("{}::{}", def.name(), v.name);
        if let Some(name) = args.iter().find_map(|a| a.name.as_ref()) {
            return Err(Diag::new(name.span, format!("`{title}` 里面直接写值，不写名字")));
        }
        if args.len() != v.fields.len() {
            let shape: Vec<String> = v.fields.iter().map(Ty::to_string).collect();
            return Err(match v.fields.len() {
                0 => Diag::new(span, format!("`{title}` 不带值，后面不用括号")),
                n => Diag::new(span, format!("`{title}` 要带 {n} 个值，这里给了 {} 个", args.len())).hint(format!("写法：{title}({})", shape.join(", "))),
            });
        }
        let mut items = Vec::new();
        for (arg, field) in args.iter().zip(&v.fields) {
            let x = self.value(&arg.value, Some(field))?;
            same(&x.ty, field, value_span(&arg.value), &format!("`{title}` 里面"))?;
            items.push(x);
        }
        Ok((Ty::Def(def.clone()), ir::ExprKind::Make(Variant::Of(k as u32), items)))
    }

    /// 造一个 struct 的值：`Token { kind: 1, text: word }`。成员要照定义里的先后写，一个不落：
    /// 各个成员的值是照定义的先后算的，写的先后要是可以不一样，里面有 `return` 的时候读到的和跑出来的就不是一回事。
    fn record(&mut self, name: &ast::Ident, fields: &[ast::FieldInit]) -> R<(Ty, ir::ExprKind)> {
        let Some(def) = self.seen_type(&name.name) else { return Err(self.no_such_type(name)) };
        let Some(shape) = def.only().filter(|_| def.record()) else {
            return Err(Diag::new(name.span, format!("`{}` 是 enum，不能用花括号造", name.name)).hint(format!("写明是哪一种情况：{}", variants_usage(&def))));
        };
        let mut items: Vec<ir::Expr> = Vec::new();
        for (k, init) in fields.iter().enumerate() {
            let Some(i) = shape.names.iter().position(|n| *n == init.name.name) else {
                return Err(Diag::new(init.name.span, format!("`{}` 没有叫 `{}` 的成员", name.name, init.name.name)).hint(format!("{} 的成员：{}", name.name, shape.names.join("、"))));
            };
            if fields[..k].iter().any(|before| before.name.name == init.name.name) {
                return Err(Diag::new(init.name.span, format!("成员 `{}` 写了两次", init.name.name)));
            }
            // 前面的都对上了、这一个又不重复，所以 `k` 一定还在成员的个数以内。
            if i != k {
                let msg = format!("造 `{}` 时成员要照定义里的先后写：这里该是 `{}`，写的是 `{}`", name.name, shape.names[k], init.name.name);
                return Err(Diag::new(init.name.span, msg).hint(format!("照这个先后，一个不落：{}", record_usage(&def))));
            }
            let x = self.value(&init.value, Some(&shape.fields[i]))?;
            same(&x.ty, &shape.fields[i], value_span(&init.value), &format!("`{}` 的成员 `{}` ", name.name, init.name.name))?;
            items.push(x);
        }
        if let Some(missing) = shape.names.get(items.len()) {
            return Err(Diag::new(name.span, format!("造 `{}` 少了成员 `{missing}`", name.name)).hint(format!("每个成员都要写出来：{}", record_usage(&def))));
        }
        Ok((Ty::Def(def.clone()), ir::ExprKind::Make(Variant::Of(0), items)))
    }

    /// 程序自己的文件里定义了却没有用到的类型。模块里的不管：模块是给别的文件用的。
    fn unused_types(&self) -> R<()> {
        match self.tfiles.first().into_iter().flatten().find(|s| s.imported.is_none() && !s.used.get()) {
            Some(s) => Err(Diag::new(self.tdecls[s.g].0.name.span, format!("类型 `{}` 没有用到", s.name)).hint("用不上就把它删掉")),
            None => Ok(()),
        }
    }

    /// 查完一个文件以后：引入了却没有用到的函数和类型。
    fn unused_imports(&self) -> R<()> {
        let funcs = self.files[self.file].iter().find_map(|v| v.imported.filter(|_| !v.used).map(|span| (span, &v.name)));
        let types = self.tfiles[self.file].iter().find_map(|s| s.imported.filter(|_| !s.used.get()).map(|span| (span, &s.name)));
        match funcs.into_iter().chain(types).min_by_key(|(span, _)| span.start) {
            Some((span, name)) => Err(Diag::new(span, format!("引入了 `{name}`，却没有用到")).hint("从 use 里去掉它。写了用不到的，读的人会以为程序真的要用")),
            None => Ok(()),
        }
    }

    /// 调用这个文件里看得见的第 `seen` 个函数：自己定义的，或者引入的。
    fn invoke(&mut self, seen: usize, args: &[ast::Arg], call: Span, name: Span) -> R<(Ty, ir::ExprKind)> {
        self.files[self.file][seen].used = true;
        let (k, imported) = (self.files[self.file][seen].k, self.files[self.file][seen].imported.is_some());
        let (title, usage) = (self.sigs[k].name.clone(), self.sigs[k].usage(imported));
        let (params, ret, letters, eqs) = (self.sigs[k].params.clone(), self.sigs[k].ret.clone(), self.sigs[k].generics.clone(), self.sigs[k].eq.clone());
        if let Some(named) = args.iter().find_map(|a| a.name.as_ref()) {
            return Err(Diag::new(named.span, format!("调用 `{title}` 时参数直接写值，不写名字")).hint(usage));
        }
        if args.len() != params.len() {
            return Err(Diag::new(call, format!("`{title}` 要 {} 个参数，这里给了 {} 个", params.len(), args.len())).hint(usage));
        }
        // 泛型函数的类型参数各是哪一种：从左到右，照着给的参数一个个定下来。不是泛型函数的话这张表是空的。
        let mut bound: Vec<Option<Ty>> = vec![None; letters.len()];
        let mut out = Vec::new();
        for (arg, (param, ty)) in args.iter().zip(&params) {
            if lent(ty) || matches!(arg.value.kind, ExprKind::Lend(_)) {
                let value = self.lend(&arg.value, &title, param, ty, &out, &usage)?;
                out.push(value);
                continue;
            }
            // 这个参数的类型已经都定了，才拿它去提示里面的 `None`、`Ok(…)` 是哪一种。
            let known = subst(ty, &letters, &bound);
            let value = self.value(&arg.value, known.as_ref())?;
            let (at, what) = (value_span(&arg.value), format!("`{title}` 的参数 `{param}` "));
            let want = match known {
                Some(want) => want,
                None => {
                    bind(ty, &value.ty, &letters, &mut bound);
                    if let Some((letter, given)) = letters.iter().zip(&bound).find_map(|(c, t)| t.as_ref().filter(|t| !data(t)).map(|t| (*c as char, t))) {
                        return Err(Diag::new(at, format!("`{title}` 的类型参数 {letter} 要的是数据，这里给的是 {given}")).hint(format!("类型参数{DATA}")));
                    }
                    // 写了 `Eq` 的类型参数：给的得是比得了的那几种。在泛型函数的定义里，给的也可以是它自己一个写了 `Eq` 的类型参数。
                    for ((letter, given), _) in letters.iter().zip(&bound).zip(&eqs).filter(|(_, eq)| **eq) {
                        match given {
                            None | Some(Ty::Int | Ty::Str | Ty::Bool) => {}
                            Some(Ty::Param(c)) if self.comparable.contains(c) => {
                                if !self.compared.contains(c) {
                                    self.compared.push(*c);
                                }
                            }
                            Some(given) => {
                                let d = Diag::new(at, format!("`{title}` 的类型参数 {} 写着 Eq，要的是能用 == 比的值，这里给的是 {given}", *letter as char));
                                return Err(match given {
                                    Ty::Param(_) => d.hint(format!("{given} 是哪一种要到调用的地方才知道，不一定比得了。在这个函数的类型参数上也写上约束：<{given}: Eq>")),
                                    _ => d.hint(EQ_TYPES),
                                });
                            }
                        }
                    }
                    let Some(want) = subst(ty, &letters, &bound) else {
                        return Err(Diag::new(at, format!("{what}要的是 {ty}，这里是 {}", value.ty)).hint(usage));
                    };
                    want
                }
            };
            same(&value.ty, &want, at, &what)?;
            out.push(value);
        }
        if letters.is_empty() {
            // 调用自己：深度那个位置上给的，得是“自己的那个参数减一个正的数字”。这样写，一眼就看得出它每一层都在变小；
            // 它会不会小过头（小于 requires 里写的下限），是预算那一层照平常核对 requires 的办法看的。
            if let (true, Some((depth, _))) = (self.me == Some(k), self.sigs[k].recur) {
                let lower = matches!(&out[depth as usize].kind, ir::ExprKind::Binary(ir::BinOp::Sub, a, b) if a.kind == ir::ExprKind::Local(depth) && matches!(b.kind, ir::ExprKind::Int(n) if n >= 1));
                if !lower {
                    let param = &params[depth as usize].0;
                    return Err(Diag::new(value_span(&args[depth as usize].value), format!("调用自己的时候，深度 `{param}` 这个位置要写成 `{param} - 1` 这样")).hint(format!(
                        "decreases {param} 说的是每调用一层 {param} 都变小。这里只认一种写法：参数 {param} 自己，减去一个不小于 1 的数字（{param} - 1、{param} - 2）。先算好放进变量里再传、写成别的式子都不行；调用之前要先看它还够不够减：if {param} <= 0 {{ return …; }}"
                    )));
                }
                self.recursed = true;
            }
            self.calls.push((k, name));
            return Ok((ret, ir::ExprKind::Invoke(k as u32, out)));
        }
        let (Some(ret), Some(types)) = (subst(&ret, &letters, &bound), bound.into_iter().collect::<Option<Vec<Ty>>>()) else {
            return Err(Diag::new(call, format!("看不出 `{title}` 的类型参数是哪一种")).hint(usage));
        };
        if !ret.fits() {
            return Err(too_big(call));
        }
        // 查泛型函数的定义时，类型里可能还带着它自己的类型参数：只记下调用了谁。
        // 别的时候类型都定了：调用的是照着这几种类型出的那一份。
        let target = if self.open { k } else { self.instance(k, types, name)? };
        self.calls.push((target, name));
        Ok((ret, ir::ExprKind::Invoke(target as u32, out)))
    }

    /// 函数的一个参数是借来的缓冲区，或者给的是借出去的缓冲区：两边要对得上。`given` 是前面几个参数给的什么。
    fn lend(&mut self, arg: &ast::Expr, title: &str, param: &str, want: &Ty, given: &[ir::Expr], usage: &str) -> R<ir::Expr> {
        let ExprKind::Lend(name) = &arg.kind else {
            let d = Diag::new(value_span(arg), format!("`{title}` 的参数 `{param}` 要借一个缓冲区"));
            return Err(match &arg.kind {
                ExprKind::Path(segs) if self.buffer_of(arg).is_some() => d.hint(format!("前面加上 &mut：&mut {}", join(segs))),
                _ => d.hint(format!("{usage}。能借的只有缓冲区：let mut xs: {want} = [];，调用的时候写 &mut xs")),
            });
        };
        if !lent(want) {
            return Err(Diag::new(arg.span, format!("`{title}` 的参数 `{param}` 要的是 {want}，不是缓冲区")).hint(usage.to_string()));
        }
        let Some(id) = self.lookup(&name.name) else { return Err(self.no_such_var(name)) };
        let local = &self.locals[id as usize];
        if !local.is_buffer() {
            return Err(Diag::new(arg.span, format!("`{}` 不是缓冲区，借不出去", name.name)).hint("别的值直接传，不写 &mut：函数拿到的是一份，改不了调用的一方的"));
        }
        if local.ty != *want {
            return Err(Diag::new(arg.span, format!("`{title}` 的参数 `{param}` 要借的是 {want}，`{}` 是 {}", name.name, local.ty)).hint("成员的类型和 max 都要一样：函数里“还放不放得下”是照它自己写的 max 核对的"));
        }
        if given.iter().any(|g| g.kind == ir::ExprKind::Lend(id)) {
            return Err(Diag::new(arg.span, format!("同一次调用里，缓冲区 `{}` 借了两次", name.name)).hint("函数里会有两个名字指着同一个缓冲区，往一个里加，另一个的长度也变了。只借一次"));
        }
        self.vars[id as usize].uses += 1;
        Ok(ir::Expr { ty: self.locals[id as usize].ty.clone(), kind: ir::ExprKind::Lend(id), at: at(arg.span) })
    }

    /// 一段查完了：没有没用过的变量的话，把它的变量交出来，腾出地方查下一段。
    fn finish(&mut self) -> R<Vec<ir::Local>> {
        self.unused()?;
        self.vars.clear();
        self.scopes.clear();
        self.params = 0;
        Ok(std::mem::take(&mut self.locals))
    }

    /// 查完之后：有没有拿到值却从来没读过的变量。
    fn unused(&self) -> R<()> {
        let first = self.vars.iter().zip(&self.locals).enumerate().filter(|(_, (v, _))| v.uses == 0).min_by_key(|(_, (v, _))| v.span.start);
        let first = match first {
            Some((i, (v, l))) if i < self.params => return Err(Diag::new(v.span, format!("参数 `{}` 从来没有用过", l.name)).hint("用不上就从参数里去掉，调用的地方也少给一个")),
            other => other.map(|(_, pair)| pair),
        };
        match first {
            Some((v, l)) if v.lent => Err(Diag::new(v.span, format!("缓冲区 `{}` 从来没有用过", l.name)).hint("它是探针往外交东西的地方：往里放用 .push(值)。用不上就从参数里去掉")),
            Some((v, l)) if l.is_buffer() => Err(Diag::new(v.span, format!("缓冲区 `{}` 只往里放，从来没有取出来过", l.name)).hint("用不上就把它和往里放的那几句一起删掉")),
            Some((v, l)) if l.mutable => Err(Diag::new(v.span, format!("`{}` 只被赋值，从来没有被读过", l.name)).hint("用不上就把它和给它赋值的那几句一起删掉")),
            Some((v, l)) => Err(Diag::new(v.span, format!("`{}` 拿到了值，却从来没有用过", l.name)).hint("用不上的值写成 `_`，比如 let (_, rest) = …; 或 for _ in 0..3 { … }")),
            None => Ok(()),
        }
    }

    // ── 类型的写法 ──────────────────────────────────────────

    fn resolve(&self, t: &ast::Type) -> R<Ty> {
        let ty = self.resolve_inner(t)?;
        if !ty.fits() {
            return Err(too_big(t.span));
        }
        Ok(ty)
    }

    fn resolve_inner(&self, t: &ast::Type) -> R<Ty> {
        match &t.kind {
            TypeKind::Tuple(items) => match items.as_slice() {
                [] => Ok(Ty::Unit),
                [one] => self.resolve(one),
                many if many.len() > MAX_TUPLE => Err(Diag::new(t.span, format!("元组最多 {MAX_TUPLE} 个成员"))),
                many => {
                    let mut tys = Vec::new();
                    for item in many {
                        let ty = self.resolve(item)?;
                        if ty.once() {
                            return Err(in_tuple(item.span, &ty));
                        }
                        tys.push(ty);
                    }
                    Ok(Ty::Tuple(tys))
                }
            },
            TypeKind::Array { item, max } => {
                let inner = self.resolve(item)?;
                if !data(&inner) {
                    return Err(Diag::new(item.span, format!("数组里放不了 {inner}")).hint(ITEMS));
                }
                if max.value == 0 || max.value > u64::from(MAX_ARRAY) {
                    return Err(Diag::new(max.span, format!("数组最多几个成员，要写 1 到 {MAX_ARRAY} 之间的数")));
                }
                Ok(Ty::array(inner, max.value as u32))
            }
            TypeKind::Named { name, args } => {
                if let Some((_, ty)) = self.bound.iter().find(|(c, _)| name.name.as_bytes() == [*c]) {
                    if !args.is_empty() {
                        return Err(Diag::new(t.span, format!("类型参数 `{}` 后面不带尖括号", name.name)).hint("类型参数代表一种数据，它自己不再带参数"));
                    }
                    return Ok(ty.clone());
                }
                // 自己定义的（或者引入的）类型。它们不会和自带的重名。
                if let Some(def) = self.seen_type(&name.name) {
                    if !args.is_empty() {
                        return Err(Diag::new(t.span, format!("`{}` 后面不带尖括号", name.name)).hint("自己定义的类型不带类型参数"));
                    }
                    return Ok(Ty::Def(def));
                }
                let (ty, arity): (fn(Vec<Ty>) -> Ty, usize) = match name.name.as_str() {
                    "Int" => (|_| Ty::Int, 0),
                    "Bool" => (|_| Ty::Bool, 0),
                    "Str" => (|_| Ty::Str, 0),
                    "Finding" => (|_| Ty::Finding, 0),
                    "Outcome" => (|_| Ty::Outcome, 0),
                    "Change" => (|_| Ty::Change, 0),
                    "FsError" => (|_| Ty::FsError, 0),
                    "Listener" => (|_| Ty::Listener, 0),
                    "Proc" => (|_| Ty::Proc, 0),
                    "Option" => (|mut a| Ty::option(a.remove(0)), 1),
                    "Seq" => (|mut a| Ty::seq(a.remove(0)), 1),
                    "Result" => (|mut a| Ty::result(a.remove(0), a.remove(0)), 2),
                    other => {
                        let d = Diag::new(name.span, format!("不认识的类型 `{other}`"));
                        if let Some(module) = self.elsewhere(other) {
                            return Err(d.hint(format!("模块 {module} 里有一个 `{other}`，这个文件没有引入它。在文件的最前面写 use {module}::{{{other}}};")));
                        }
                        return Err(match other {
                            "String" | "Text" => d.hint("文字的类型叫 Str"),
                            "Vec" | "List" | "Array" => d.hint("数组的类型写成 [Str; max 8]；边走边切出来的一串值叫 Seq<T>"),
                            "Iter" => d.hint("一串值的类型叫 Seq<T>"),
                            "I64" | "I32" | "U64" | "U32" | "Usize" | "Integer" | "Number" => d.hint("整数只有一种，叫 Int"),
                            "Byte" => Diag::new(name.span, "Byte 不是一种值，只能当缓冲区的成员").hint("一个字节放在 Int 里（0 到 255）。缓冲区写成 [Byte; max 4K]：放进去、取出来的都是 Int，一个只占一个字节"),
                            "U8" => d.hint("整数只有一种，叫 Int。缓冲区的成员可以是 Byte：out: &mut [Byte; max 4K]"),
                            "Boolean" => d.hint("布尔值的类型叫 Bool"),
                            _ if other.len() == 1 => d.hint(format!("单个大写字母是泛型函数的类型参数，要先写在函数名后面：fn 名字<{other}>(x: {other}) -> {other} {{ … }}。check、probe、fix 自己不带类型参数")),
                            _ => d.hint(TYPES),
                        });
                    }
                };
                if args.len() != arity {
                    let want = if arity == 0 { "不带参数".to_string() } else { format!("要带 {arity} 个类型参数") };
                    return Err(Diag::new(t.span, format!("`{}` {want}，这里写了 {} 个", name.name, args.len())));
                }
                let inner: Vec<Ty> = args.iter().map(|a| self.resolve(a)).collect::<R<_>>()?;
                if name.name == "Seq" && inner.iter().any(Ty::once) {
                    return Err(Diag::new(t.span, format!("一串值里放不了{}", once_name(&inner[0]))).hint("回执和结论都要恰好交代一次，只能一份一份地拿在变量里"));
                }
                Ok(ty(inner))
            }
        }
    }

    // ── 块和语句 ────────────────────────────────────────────

    fn block(&mut self, b: &ast::Block, want: Option<&Ty>) -> R<ir::Block> {
        self.scopes.push(Vec::new());
        let mut stmts = Vec::new();
        let mut left = false;
        for s in &b.stmts {
            if left {
                return Err(unreachable(s.span));
            }
            let stmt = self.stmt(s)?;
            left = matches!(&stmt, ir::Stmt::Expr(e) if e.ty == Ty::Never);
            stmts.push(stmt);
        }
        let tail = match &b.tail {
            Some(e) if left => return Err(unreachable(e.span)),
            Some(e) => Some(Box::new(self.expr(e, want)?)),
            None => None,
        };
        self.scopes.pop();
        let ty = if left { Ty::Never } else { tail.as_ref().map_or(Ty::Unit, |e| e.ty.clone()) };
        Ok(ir::Block { stmts, tail, ty })
    }

    fn stmt(&mut self, s: &ast::Stmt) -> R<ir::Stmt> {
        match &s.kind {
            StmtKind::Let { mutable, pat, ty, init, else_ } => {
                // `let mut xs: [T; max N] = [];`：一个缓冲区。
                if let (true, Some(whole)) = (*mutable, ty) {
                    if let TypeKind::Array { item, max } = &whole.kind {
                        return self.buffer(pat, whole, item, max, init, else_.as_ref());
                    }
                }
                let want = ty.as_ref().map(|t| self.resolve(t)).transpose()?;
                let init_ir = self.value(init, want.as_ref())?;
                if let Some(want) = &want {
                    same(&init_ir.ty, want, value_span(init), "左边写明")?;
                }
                if *mutable && init_ir.ty.once() {
                    let what = once_name(&init_ir.ty);
                    return Err(Diag::new(pat.span, format!("{what}不能放进可变的变量")).hint(format!("{what}拿到就不变，交出去一次就没有了。去掉 mut")));
                }
                if *mutable && init_ir.ty.has_array() {
                    return Err(Diag::new(pat.span, "数组不能放进可变的变量").hint(format!("数组造出来就不变。去掉 mut；要换一组值，另起一个名字。要一个一个往里加的是缓冲区，{BUFFER_SHAPE}")));
                }
                // else 里看不到这个 let 声明的变量，所以先查 else，再声明。
                let else_ir = match else_ {
                    Some(b) => {
                        let block = self.block(b, None)?;
                        if block.ty != Ty::Never {
                            return Err(Diag::new(b.span, "let … else 的 else 里必须离开").hint("else 是“对不上的时候怎么办”，最后要用 return …;、continue; 或 break; 离开"));
                        }
                        Some(block)
                    }
                    None => None,
                };
                let pat_ir = self.pattern(pat, &init_ir.ty, *mutable, false, &mut Vec::new())?;
                if else_.is_some() && !once::complement_clean(&pat_ir, &init_ir.ty) {
                    return Err(Diag::new(pat.span, "这个模式对不上的时候，值里可能带着回执，else 里却拿不到它").hint("用 match 把每种情况都写出来，带着回执的那一支要交代它。只有对不上的情况里一定没有回执的时候才能用 let … else，比如 let Ok(change) = fs::tighten(\"/路径\") else { … };"));
                }
                match (self.missing(&[&pat_ir], &init_ir.ty, pat.span)?, else_) {
                    (Some(gap), None) => {
                        let also = if gap == "_" { "别的值".to_string() } else { format!("`{gap}`") };
                        Err(Diag::new(pat.span, format!("这个模式不一定对得上：值也可能是{also}")).hint("写成 let … = … else { … }; 在对不上的时候离开；或者用 match 把每种情况都写出来"))
                    }
                    (None, Some(b)) => Err(Diag::new(b.span, "这个模式一定对得上，else 永远用不到").hint("去掉 else { … }")),
                    _ => Ok(ir::Stmt::Let { pat: pat_ir, init: init_ir, else_: else_ir }),
                }
            }
            StmtKind::For { pat, iter, body } => {
                let (iter_ir, item) = match iter {
                    ast::Iter::Range { lo, hi } => {
                        let lo_ir = self.value(lo, Some(&Ty::Int))?;
                        same(&lo_ir.ty, &Ty::Int, lo.span, "范围的下界")?;
                        let hi_ir = self.value(hi, Some(&Ty::Int))?;
                        same(&hi_ir.ty, &Ty::Int, hi.span, "范围的上界")?;
                        (ir::Iter::Range(lo_ir, hi_ir), Ty::Int)
                    }
                    ast::Iter::Expr(e) => {
                        if let Some(id) = self.buffer_of(e) {
                            let xs = &self.locals[id as usize].name;
                            return Err(Diag::new(e.span, format!("缓冲区 `{xs}` 不能直接遍历")).hint(format!("缓冲区的长度会变，要按下标走：for i in 0..{xs}.len() {{ let x = {xs}[i]; … }}")));
                        }
                        let it = self.value(e, None)?;
                        let item = match &it.ty {
                            Ty::Seq(item) | Ty::Array(item, _) => (**item).clone(),
                            other => {
                                let hint = match other {
                                    Ty::Str => "要一行一行看就写 .lines()，要按分隔符拆开就写 .split(\"…\")",
                                    Ty::Int => "要数数就写范围：for i in 0..10 { … }",
                                    Ty::Option(_) | Ty::Result(..) => "先把它拆开：let Some(x) = … else { … }; 或 let Ok(x) = … else { … };",
                                    _ => "能遍历的有：text.lines()、text.split(\"…\")、host::listeners()、host::procs()、数组，以及 下界..上界",
                                };
                                return Err(Diag::new(e.span, format!("for 要遍历一串值，这里是 {other}")).hint(hint));
                            }
                        };
                        (ir::Iter::Each(it), item)
                    }
                };
                self.scopes.push(Vec::new());
                let pat_ir = self.pattern(pat, &item, false, false, &mut Vec::new())?;
                if self.missing(&[&pat_ir], &item, pat.span)?.is_some() {
                    return Err(Diag::new(pat.span, "for 的模式必须一定对得上").hint("先用变量名接住，再在循环体里写 let … else { continue; };"));
                }
                self.loops += 1;
                let body_ir = self.block(body, None)?;
                self.loops -= 1;
                self.scopes.pop();
                if !matches!(body_ir.ty, Ty::Unit | Ty::Never) {
                    return Err(dropped(body.tail.as_ref().map_or(body.span, |e| value_span(e)), &body_ir.ty));
                }
                Ok(ir::Stmt::For { pat: pat_ir, iter: iter_ir, body: body_ir, at: at(s.span) })
            }
            StmtKind::Assign { target, op, value } => {
                let Some(id) = self.lookup(&target.name) else { return Err(self.no_such_var(target)) };
                let local = &self.locals[id as usize];
                if local.is_buffer() {
                    return Err(Diag::new(target.span, format!("缓冲区 `{}` 不能整个换掉", target.name)).hint(format!("{BUFFER_USES}。要从头再来，另声明一个")));
                }
                if !local.mutable {
                    return Err(Diag::new(target.span, format!("`{}` 不能再赋值", target.name)).hint(format!("要改它的值，声明的时候写成 let mut {} = …;", target.name)));
                }
                let ty = local.ty.clone();
                let rhs = self.value(value, Some(&ty))?;
                let op = match op {
                    AssignOp::Set => {
                        same(&rhs.ty, &ty, value_span(value), &format!("`{}` ", target.name))?;
                        return Ok(ir::Stmt::Assign { local: id, value: rhs });
                    }
                    AssignOp::Add => ir::BinOp::Add,
                    AssignOp::Sub => ir::BinOp::Sub,
                    AssignOp::Mul => ir::BinOp::Mul,
                };
                // x += 1 就是 x = x + 1。这一次读不算“用过”：只加不看的变量等于没用。
                if ty != Ty::Int {
                    return Err(Diag::new(target.span, format!("`{}=` 只能用在 Int 上，`{}` 是 {ty}", op.symbol(), target.name)));
                }
                same(&rhs.ty, &Ty::Int, value_span(value), &format!("`{}=` 右边", op.symbol()))?;
                let old = ir::Expr { ty: Ty::Int, kind: ir::ExprKind::Local(id), at: at(target.span) };
                Ok(ir::Stmt::Assign { local: id, value: ir::Expr { ty: Ty::Int, kind: ir::ExprKind::Binary(op, Box::new(old), Box::new(rhs)), at: at(s.span) } })
            }
            StmtKind::Put { target, index, value } => {
                let Some(id) = self.lookup(&target.name) else { return Err(self.no_such_var(target)) };
                let (local, name) = (&self.locals[id as usize], &target.name);
                let item = match &local.ty {
                    Ty::Array(item, _) if local.mutable => item.member().clone(),
                    Ty::Array(..) => return Err(Diag::new(target.span, "数组的成员不能改").hint(format!("数组造出来就不变。成员要改的话，把 `{name}` 声明成缓冲区：let mut {name}: [类型; max N] = []; 再用 {name}.push(值); 一个一个往里加"))),
                    Ty::Str => return Err(Diag::new(target.span, "文字里的字节不能改").hint("文字造出来就不变。要的是其中一段，用 .substr(起点, 长度)")),
                    other => return Err(Diag::new(target.span, format!("`{name}` 是 {other}，没有成员可改")).hint(format!("能写 变量[下标] = 值; 的只有缓冲区。{BUFFER_SHAPE}"))),
                };
                let index_ir = self.value(index, Some(&Ty::Int))?;
                same(&index_ir.ty, &Ty::Int, value_span(index), "下标")?;
                let value_ir = self.value(value, Some(&item))?;
                same(&value_ir.ty, &item, value_span(value), &format!("缓冲区 `{name}` 的成员"))?;
                self.give(id);
                Ok(ir::Stmt::Put { local: id, index: index_ir, value: value_ir })
            }
            StmtKind::Expr(e) => {
                // `xs.push(值);`：往缓冲区里加一个。它是一句话，不是表达式。
                if let ExprKind::MethodCall { recv, name, args } = &e.kind {
                    if let (Some(id), "push") = (self.buffer_of(recv), name.name.as_str()) {
                        return self.push(id, args, name.span.to(e.span));
                    }
                }
                let expr = self.expr(e, None)?;
                if !matches!(expr.ty, Ty::Unit | Ty::Never) {
                    return Err(dropped(value_span(e), &expr.ty));
                }
                Ok(ir::Stmt::Expr(expr))
            }
        }
    }

    // ── 表达式 ──────────────────────────────────────────────

    /// 一个要拿来用的值：不能是 `return` 这种不留下值的东西。
    fn value(&mut self, e: &ast::Expr, want: Option<&Ty>) -> R<ir::Expr> {
        let expr = self.expr(e, want)?;
        if expr.ty == Ty::Never {
            return Err(Diag::new(e.span, "这里要一个值，可是这一段只会离开，不会留下值").hint("return、break、continue 不能当值用"));
        }
        Ok(expr)
    }

    /// `want` 是上下文希望的类型，只是个提示（用来确定 `None`、`Ok(…)` 是哪一种）；对不对得上由调用的地方查。
    fn expr(&mut self, e: &ast::Expr, want: Option<&Ty>) -> R<ir::Expr> {
        let (ty, kind) = match &e.kind {
            ExprKind::Int(n) => (Ty::Int, ir::ExprKind::Int(int(*n, false, e.span)?)),
            ExprKind::Str(s) => (Ty::Str, ir::ExprKind::Str(s.clone())),
            ExprKind::Bool(b) => (Ty::Bool, ir::ExprKind::Bool(*b)),
            ExprKind::Path(segs) => self.path(segs, e.span, want)?,
            // 借给自己写的函数的那一种，在 `invoke` 里就接走了。
            ExprKind::Lend(_) => return Err(Diag::new(e.span, "缓冲区只能借给自己写的函数").hint(LEND_SHAPE)),
            ExprKind::Unary { op, expr } => {
                let inner = self.value(expr, None)?;
                let (op, ty, symbol) = match op {
                    UnOp::Not => (ir::UnOp::Not, Ty::Bool, "!"),
                    UnOp::Neg => (ir::UnOp::Neg, Ty::Int, "-"),
                };
                same(&inner.ty, &ty, expr.span, &format!("`{symbol}` 后面"))?;
                (ty, ir::ExprKind::Unary(op, Box::new(inner)))
            }
            ExprKind::Binary { op, lhs, rhs } => self.binary(*op, lhs, rhs, e.span)?,
            ExprKind::Call { callee, args } => {
                let Some(last) = callee.last() else { return Err(Diag::new(e.span, "这里少了函数的名字")) };
                if upper(&last.name) {
                    match Variant::lookup(&join(callee)) {
                        Some(v) => self.make(v, args, e.span, want)?,
                        None => self.make_own(callee, args, e.span)?,
                    }
                } else if let Some(seen) = self.files[self.file].iter().position(|v| callee.len() == 1 && v.name == last.name) {
                    self.invoke(seen, args, e.span, span_of(callee, e.span))?
                } else {
                    let Some(f) = stdlib::function(&join(callee)) else { return Err(self.no_such_fn(callee, span_of(callee, e.span))) };
                    self.usable(f, span_of(callee, e.span))?;
                    (f.ret(None), ir::ExprKind::Call(f, self.args(f, args, e.span)?))
                }
            }
            ExprKind::MethodCall { recv, name, args } if self.buffer_of(recv).is_some() => {
                let Some(id) = self.buffer_of(recv) else { return Err(Diag::new(recv.span, "这里要一个缓冲区")) };
                let xs = self.locals[id as usize].name.clone();
                match name.name.as_str() {
                    "len" => {
                        self.args(Func::ArrayLen, args, name.span.to(e.span))?;
                        self.vars[id as usize].uses += 1;
                        let whole = ir::Expr { ty: self.locals[id as usize].ty.clone(), kind: ir::ExprKind::Local(id), at: at(recv.span) };
                        (Ty::Int, ir::ExprKind::Call(Func::ArrayLen, vec![whole]))
                    }
                    "push" => return Err(Diag::new(name.span.to(e.span), format!("`{xs}.push(…)` 是一句话，不交出值")).hint(format!("单独写成一句，后面带分号：{xs}.push(值);"))),
                    "pop" | "remove" | "clear" | "truncate" | "drain" | "insert" => return Err(Diag::new(name.span, format!("缓冲区没有 `{}`", name.name)).hint(format!("缓冲区只往后加，不往外拿、不清空。{BUFFER_USES}。要当栈用，另拿一个可变的整数记着“现在用到第几个”"))),
                    other => return Err(Diag::new(name.span, format!("缓冲区没有 `{other}` 这个方法")).hint(BUFFER_USES)),
                }
            }
            ExprKind::MethodCall { recv, name, args } => {
                let recv_ir = self.value(recv, None)?;
                let Some(f) = stdlib::method(&recv_ir.ty, &name.name) else { return Err(no_such_method(&recv_ir.ty, name)) };
                let mut ret = f.ret(Some(&recv_ir.ty));
                let mut all = vec![recv_ir];
                all.extend(self.args(f, args, name.span.to(e.span))?);
                if f == Func::SeqCollect {
                    ret = self.collected(&all, name.span.to(e.span))?;
                }
                (ret, ir::ExprKind::Call(f, all))
            }
            ExprKind::Array(items) => {
                if items.len() > MAX_ARRAY as usize {
                    return Err(Diag::new(e.span, format!("数组最多 {MAX_ARRAY} 个成员，这里有 {} 个", items.len())));
                }
                let hint = match want {
                    Some(Ty::Array(item, _)) => Some((**item).clone()),
                    _ => None,
                };
                let mut out: Vec<ir::Expr> = Vec::new();
                for item in items {
                    let first = out.first().map(|x| x.ty.clone());
                    let x = self.value(item, first.as_ref().or(hint.as_ref()))?;
                    match &first {
                        Some(first) => same(&x.ty, first, value_span(item), "数组的成员要是同一种值：前面的成员")?,
                        None if !data(&x.ty) => return Err(Diag::new(value_span(item), format!("数组里放不了 {}", x.ty)).hint(ITEMS)),
                        None => {}
                    }
                    out.push(x);
                }
                let Some(first) = out.first() else { return Err(Diag::new(e.span, "数组里至少要有一个成员").hint(format!("空的数组看不出成员是什么类型，也没有用处。空的 `[]` 只用来声明缓冲区，{BUFFER_SHAPE}"))) };
                (Ty::array(first.ty.clone(), out.len() as u32), ir::ExprKind::Array(out))
            }
            ExprKind::Index { recv, index } if self.buffer_of(recv).is_some() => {
                let Some(id) = self.buffer_of(recv) else { return Err(Diag::new(recv.span, "这里要一个缓冲区")) };
                let item = match &self.locals[id as usize].ty {
                    Ty::Array(item, _) => item.member().clone(),
                    other => other.clone(),
                };
                self.vars[id as usize].uses += 1;
                let index_ir = self.value(index, Some(&Ty::Int))?;
                same(&index_ir.ty, &Ty::Int, value_span(index), "下标")?;
                (item, ir::ExprKind::Index(id, Box::new(index_ir)))
            }
            ExprKind::Index { recv, index } => {
                let recv_ir = self.value(recv, None)?;
                let item = match &recv_ir.ty {
                    Ty::Array(item, _) => (**item).clone(),
                    // 文字按下标取，取到的是第几个字节（0 到 255 的整数）。
                    Ty::Str => Ty::Int,
                    Ty::Seq(_) => return Err(Diag::new(recv.span, "一串值是边走边切出来的，不能按下标取").hint("先收成数组：let Some(parts) = … .collect(max: 8) else { … }; 再写 parts[0]。只取一个的话用 .nth(n)，它给出 Option")),
                    Ty::Tuple(_) => return Err(Diag::new(recv.span, "元组不能按下标取").hint("用模式把元组拆开：let (a, b) = …;")),
                    other => return Err(Diag::new(recv.span, format!("下标只能用在数组和文字上，这里是 {other}"))),
                };
                let ir::ExprKind::Local(id) = recv_ir.kind else {
                    return Err(match recv_ir.ty {
                        Ty::Str => Diag::new(recv.span, "下标只能用在变量上").hint("先给这段文字起个名字：let text = …; 再写 text[0]"),
                        _ => Diag::new(recv.span, "下标只能用在变量上").hint("先给这个数组起个名字：let parts = …; 再写 parts[0]"),
                    });
                };
                // 够不够长是对着“这个变量里的文字有多长”核对的：变量会变的话，这句话就说不成了。
                if recv_ir.ty == Ty::Str && self.locals[id as usize].mutable {
                    let name = &self.locals[id as usize].name;
                    return Err(Diag::new(recv.span, format!("`{name}` 是可变的变量，里面的文字不能按下标取")).hint(format!("先放进一个不可变的变量里：let text = {name}; 再写 text[0]")));
                }
                let index_ir = self.value(index, Some(&Ty::Int))?;
                same(&index_ir.ty, &Ty::Int, value_span(index), "下标")?;
                (item, ir::ExprKind::Index(id, Box::new(index_ir)))
            }
            ExprKind::Field { recv, name } => {
                let recv_ir = self.value(recv, None)?;
                // struct 的成员：照定义里的第几个取。
                let own = match &recv_ir.ty {
                    Ty::Def(def) if def.record() => def.only().and_then(|shape| shape.names.iter().position(|n| *n == name.name).map(|i| (i, shape.fields[i].clone()))),
                    _ => None,
                };
                match own {
                    Some((i, ty)) => (ty, ir::ExprKind::Field(Box::new(recv_ir), Field::Part(i as u32))),
                    None => {
                        let Some(field) = stdlib::field(&recv_ir.ty, &name.name) else { return Err(no_such_field(&recv_ir.ty, name)) };
                        (field.ty(), ir::ExprKind::Field(Box::new(recv_ir), field))
                    }
                }
            }
            ExprKind::Record { name, fields } => self.record(name, fields)?,
            ExprKind::Tuple(items) => match items.len() {
                0 => (Ty::Unit, ir::ExprKind::Tuple(Vec::new())),
                1 => return Err(Diag::new(e.span, "只有一个成员的元组没有用处").hint("去掉括号里的逗号")),
                n if n > MAX_TUPLE => return Err(Diag::new(e.span, format!("元组最多 {MAX_TUPLE} 个成员，这里有 {n} 个"))),
                n => {
                    let wants = match want {
                        Some(Ty::Tuple(tys)) if tys.len() == n => Some(tys),
                        _ => None,
                    };
                    let mut out = Vec::new();
                    for (i, item) in items.iter().enumerate() {
                        let x = self.value(item, wants.map(|w| &w[i]))?;
                        if x.ty.once() {
                            return Err(in_tuple(value_span(item), &x.ty));
                        }
                        out.push(x);
                    }
                    (Ty::Tuple(out.iter().map(|x| x.ty.clone()).collect()), ir::ExprKind::Tuple(out))
                }
            },
            ExprKind::Block(b) => {
                let block = self.block(b, want)?;
                (block.ty.clone(), ir::ExprKind::Block(block))
            }
            ExprKind::If { cond, then, else_ } => {
                let cond_ir = self.value(cond, Some(&Ty::Bool))?;
                if cond_ir.ty != Ty::Bool {
                    let d = Diag::new(cond.span, format!("if 的条件要的是 Bool，这里是 {}", cond_ir.ty));
                    return Err(match &cond_ir.ty {
                        Ty::Int => d.hint("数字不能直接当条件，写成比较：x != 0 或 x > 0"),
                        Ty::Option(_) | Ty::Result(..) => d.hint("要看它有没有值，用 match 或 let … else"),
                        Ty::Str => d.hint("要看文字是不是空的，写 !x.is_empty()"),
                        _ => d,
                    });
                }
                let then_ir = self.block(then, want)?;
                match else_ {
                    None => {
                        if !matches!(then_ir.ty, Ty::Unit | Ty::Never) {
                            let span = then.tail.as_ref().map_or(then.span, |t| value_span(t));
                            let hint = if then_ir.ty == Ty::Finding {
                                "要用它结束检查，就写 return …;；否则补上 else { … }"
                            } else if then_ir.ty == Ty::Outcome {
                                "要用它结束修复，就写 return …;；否则补上 else { … }"
                            } else { "补上 else { … }，让两边都有值；用不上这个值就删掉它" };
                            return Err(Diag::new(span, format!("这个 if 没有 else，可是它里面留下了一个 {}", then_ir.ty)).hint(hint));
                        }
                        (Ty::Unit, ir::ExprKind::If(Box::new(cond_ir), then_ir, None))
                    }
                    Some(other) => {
                        let hint = if then_ir.ty == Ty::Never { want.cloned() } else { Some(then_ir.ty.clone()) };
                        let other_ir = self.expr(other, hint.as_ref())?;
                        let Some(ty) = merge(&then_ir.ty, &other_ir.ty) else {
                            return Err(Diag::new(value_span(other), format!("if 的两个分支要给出同一种值：前一个是 {}，这一个是 {}", then_ir.ty, other_ir.ty)));
                        };
                        (ty, ir::ExprKind::If(Box::new(cond_ir), then_ir, Some(Box::new(other_ir))))
                    }
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                let subject = self.value(scrutinee, None)?;
                let mut out = Vec::new();
                let mut ty = Ty::Never;
                for arm in arms {
                    self.scopes.push(Vec::new());
                    let pat = self.pattern(&arm.pat, &subject.ty, false, false, &mut Vec::new())?;
                    let guard = match &arm.guard {
                        Some(g) => {
                            let guard = self.value(g, Some(&Ty::Bool))?;
                            same(&guard.ty, &Ty::Bool, g.span, "这一支的条件")?;
                            Some(guard)
                        }
                        None => None,
                    };
                    let hint = if ty == Ty::Never { want.cloned() } else { Some(ty.clone()) };
                    let body = self.expr(&arm.body, hint.as_ref())?;
                    self.scopes.pop();
                    let Some(merged) = merge(&ty, &body.ty) else {
                        return Err(Diag::new(value_span(&arm.body), format!("match 的每一支要给出同一种值：前面是 {ty}，这一支是 {}", body.ty)));
                    };
                    ty = merged;
                    out.push(ir::Arm { pat, guard, body });
                }
                // 带条件的那几支不算数：条件可能不成立。
                let sure: Vec<&ir::Pat> = out.iter().filter(|a| a.guard.is_none()).map(|a| &a.pat).collect();
                let keyword = Span { start: e.span.start, end: (e.span.start + 5).min(e.span.end) };
                if let Some(gap) = self.missing(&sure, &subject.ty, keyword)? {
                    let d = if gap == "_" { Diag::new(keyword, "match 没有写全：还有别的值没有管") } else { Diag::new(keyword, format!("match 没有写全：漏了 `{gap}`")) };
                    let guarded = out.iter().any(|a| a.guard.is_some());
                    return Err(d.hint(if guarded { "带 if 条件的那几支不算数（条件可能不成立）。在最后加一支 `_ => …` 兜底" } else { "把漏掉的情况补上；其余情况都一样处理的话，在最后加一支 `_ => …`" }));
                }
                (ty, ir::ExprKind::Match(Box::new(subject), out))
            }
            ExprKind::Return(value) => {
                let Some(value) = value else { 
                    return Err(if self.ret == Ty::Finding {
                        Diag::new(e.span, "return 后面要写结论").hint("比如 return Finding::pass();")
                    } else if self.ret == Ty::Outcome {
                        Diag::new(e.span, "return 后面要写结论").hint("比如 return Outcome::nothing(\"不用改\");")
                    } else {
                        Diag::new(e.span, format!("return 后面要写一个 {}", self.ret))
                    });
                };
                let want = self.ret.clone();
                let result = self.value(value, Some(&want))?;
                same(&result.ty, &want, value_span(value), "return 后面")?;
                (Ty::Never, ir::ExprKind::Return(Box::new(result)))
            }
            ExprKind::Break | ExprKind::Continue => {
                let (word, kind) = if e.kind == ExprKind::Break { ("break", ir::ExprKind::Break) } else { ("continue", ir::ExprKind::Continue) };
                if self.loops == 0 {
                    return Err(Diag::new(e.span, format!("{word} 只能写在 for 循环里")).hint("要结束整项检查，用 return 加上结论"));
                }
                (Ty::Never, kind)
            }
        };
        // 回执和结论只在修复自己的程序体里：恰好用一次是在那里查的（`once`），别处没有东西看着。
        if ty.once() && self.ret != Ty::Outcome {
            let what = once_name(&ty);
            return Err(if self.fix {
                Diag::new(e.span, format!("函数里不能有{what}")).hint("动手、交代回执、下结论都只能写在 fix 自己的程序体里。让函数交出 Bool 或 Option<…>，由 fix 决定怎么做")
            } else {
                Diag::new(e.span, format!("只有修复里才有{what}（{ty}）")).hint("Change（回执）和 Outcome（结论）是修复（fix）里的东西。检查是只读的，结论是 Finding；探针和函数只算数据")
            });
        }
        // 类型只有在这两处会越包越大。
        if matches!(kind, ir::ExprKind::Tuple(_) | ir::ExprKind::Make(..) | ir::ExprKind::Array(_) | ir::ExprKind::Call(Func::SeqCollect, _)) && !ty.fits() {
            return Err(too_big(e.span));
        }
        Ok(ir::Expr { ty, kind, at: at(e.span) })
    }

    /// 这个表达式是不是单单一个缓冲区变量的名字。
    fn buffer_of(&self, e: &ast::Expr) -> Option<LocalId> {
        let ExprKind::Path(segs) = &e.kind else { return None };
        let [only] = segs.as_slice() else { return None };
        self.lookup(&only.name).filter(|id| self.locals[*id as usize].is_buffer())
    }

    /// 缓冲区的类型 `[T; max N]`：和数组同一种写法，只是能大得多。
    fn buffer_type(&self, whole: &ast::Type, item: &ast::Type, max: &ast::Max) -> R<Ty> {
        // `Byte` 只在这里认：它是缓冲区的成员，不是一种值。
        let byte = matches!(&item.kind, TypeKind::Named { name, args } if name.name == "Byte" && args.is_empty());
        let inner = if byte { Ty::Byte } else { self.resolve(item)? };
        if !byte && !data(&inner) {
            return Err(Diag::new(item.span, format!("缓冲区里放不了 {inner}")).hint(format!("{ITEMS}；缓冲区另外还能放 Byte（一个成员一个字节）")));
        }
        if max.value == 0 || max.value > u64::from(MAX_BUFFER) {
            return Err(Diag::new(max.span, format!("缓冲区最多几个成员，要写 1 到 {MAX_BUFFER} 之间的数")));
        }
        let ty = Ty::array(inner, max.value as u32);
        if !ty.fits() {
            return Err(too_big(whole.span));
        }
        Ok(ty)
    }

    /// `let mut xs: [T; max N] = [];`：声明一个缓冲区。它的类型就是数组的类型，只是放在可变的变量里；
    /// 最多几个成员可以比数组大得多，一开始总是空的。
    fn buffer(&mut self, pat: &ast::Pat, whole: &ast::Type, item: &ast::Type, max: &ast::Max, init: &ast::Expr, else_: Option<&ast::Block>) -> R<ir::Stmt> {
        let ty = self.buffer_type(whole, item, max)?;
        if !matches!(pat.kind, PatKind::Bind(_)) {
            return Err(Diag::new(pat.span, "缓冲区要用一个变量名接住").hint(BUFFER_SHAPE));
        }
        if !matches!(&init.kind, ExprKind::Array(items) if items.is_empty()) {
            return Err(Diag::new(value_span(init), "缓冲区一开始是空的，等号后面只能写 `[]`").hint(format!("{BUFFER_SHAPE}。造出来就不变的那一种是数组，不带 mut")));
        }
        if let Some(b) = else_ {
            return Err(Diag::new(b.span, "这个模式一定对得上，else 永远用不到").hint("去掉 else { … }"));
        }
        // 检查和修复自己的文件里：当场就说。模块里的函数要等知道了是谁在用它（`link`）。
        if !self.probe && self.file == 0 {
            return Err(probes_only(pat.span));
        }
        self.buffer.get_or_insert(pat.span);
        let pat_ir = self.pattern(pat, &ty, true, false, &mut Vec::new())?;
        Ok(ir::Stmt::Let { pat: pat_ir, init: ir::Expr { ty, kind: ir::ExprKind::Array(Vec::new()), at: at(init.span) }, else_: None })
    }

    /// `xs.push(值);`
    fn push(&mut self, id: LocalId, args: &[ast::Arg], call: Span) -> R<ir::Stmt> {
        let xs = self.locals[id as usize].name.clone();
        let item = match &self.locals[id as usize].ty {
            Ty::Array(item, _) => item.member().clone(),
            other => other.clone(),
        };
        let usage = format!("写法：{xs}.push(值);");
        let [arg] = args else { return Err(Diag::new(call, format!("`push` 要一个参数：要加进去的那个值，这里给了 {} 个", args.len())).hint(usage)) };
        if let Some(name) = &arg.name {
            return Err(Diag::new(name.span, "`push` 的参数直接写值，不写名字").hint(usage));
        }
        let value = self.value(&arg.value, Some(&item))?;
        same(&value.ty, &item, value_span(&arg.value), &format!("缓冲区 `{xs}` 的成员"))?;
        self.give(id);
        Ok(ir::Stmt::Push { local: id, value })
    }

    /// 往缓冲区里放了东西。借来的缓冲区，放进去就是交给调用的一方：算用过。自己声明的不算，要取出来过才算。
    fn give(&mut self, id: LocalId) {
        let var = &mut self.vars[id as usize];
        var.uses += u32::from(var.lent);
    }

    /// 一个没带括号的名字：变量，或者不带成员的变体。
    fn path(&mut self, segs: &[ast::Ident], span: Span, want: Option<&Ty>) -> R<(Ty, ir::ExprKind)> {
        let Some(last) = segs.last() else { return Err(Diag::new(span, "这里少了一个名字")) };
        if let ([only], false) = (segs, upper(&last.name)) {
            let Some(id) = self.lookup(&only.name) else {
                return Err(match self.files[self.file].iter().find(|v| v.name == only.name) {
                    Some(v) => Diag::new(span, format!("`{}` 是函数，要带括号调用", only.name)).hint(self.sigs[v.k].usage(v.imported.is_some())),
                    None => self.no_such_var(only),
                });
            };
            if self.locals[id as usize].is_buffer() {
                return Err(Diag::new(span, format!("缓冲区 `{}` 不能整个拿来用", only.name)).hint(format!("{BUFFER_USES}。要把里面的东西交出去，一个一个取出来；要让函数往里加，借给它：f(&mut {})", only.name)));
            }
            self.vars[id as usize].uses += 1;
            return Ok((self.locals[id as usize].ty.clone(), ir::ExprKind::Local(id)));
        }
        let name = join(segs);
        if !upper(&last.name) {
            return Err(match stdlib::function(&name) {
                Some(f) => Diag::new(span, format!("`{name}` 是函数，要带括号调用")).hint(format!("写法：{}", f.usage())),
                None => self.no_such_fn(segs, span),
            });
        }
        match Variant::lookup(&name) {
            Some(v) => self.make(v, &[], span, want),
            None => self.make_own(segs, &[], span),
        }
    }

    /// 造一个变体的值。
    fn make(&mut self, v: Variant, args: &[ast::Arg], span: Span, want: Option<&Ty>) -> R<(Ty, ir::ExprKind)> {
        if let Some(name) = args.iter().find_map(|a| a.name.as_ref()) {
            return Err(Diag::new(name.span, format!("`{}` 里面直接写值，不写名字", v.name())));
        }
        if args.len() != v.arity() {
            return Err(match v.arity() {
                0 => Diag::new(span, format!("`{}` 不带成员，后面不用括号", v.name())),
                _ => Diag::new(span, format!("`{0}` 要带一个值：{0}(…)", v.name())),
            });
        }
        let (ty, items) = match (v, args) {
            (Variant::None, _) => match want {
                Some(ty @ Ty::Option(_)) => (ty.clone(), Vec::new()),
                _ => return Err(Diag::new(span, "看不出这个 None 是哪一种 Option").hint("写明类型，比如 let mut best: Option<Int> = None;")),
            },
            (Variant::Some, [arg]) => {
                let inner = match want {
                    Some(Ty::Option(inner)) => Some(&**inner),
                    _ => None,
                };
                let x = self.value(&arg.value, inner)?;
                (Ty::option(x.ty.clone()), vec![x])
            }
            (Variant::Ok | Variant::Err, [arg]) => {
                let Some(Ty::Result(ok, err)) = want else {
                    return Err(Diag::new(span, format!("看不出这个 {}(…) 的另一半是什么类型", v.name())).hint("写明类型，比如 let r: Result<Int, FsError> = …;"));
                };
                let side = if v == Variant::Ok { ok } else { err };
                let x = self.value(&arg.value, Some(side))?;
                same(&x.ty, side, value_span(&arg.value), &format!("`{}` 里面", v.name()))?;
                (Ty::Result(ok.clone(), err.clone()), vec![x])
            }
            _ => (Ty::FsError, Vec::new()),
        };
        Ok((ty, ir::ExprKind::Make(v, items)))
    }

    /// `一串值.collect(max: N)` 交出什么：`Option<[T; max N]>`。`all` 是接收者和 `max:` 后面的那个值。
    fn collected(&self, all: &[ir::Expr], call: Span) -> R<Ty> {
        const SHAPE: &str = "写法：text.split(\":\").collect(max: 8)。这串值不止 8 个的时候给出 None，不会悄悄只收前 8 个";
        let (Some(recv), Some(max)) = (all.first(), all.get(1)) else { return Err(Diag::new(call, "`.collect()` 少了参数 `max`").hint(SHAPE)) };
        let at = Span { start: max.at.start, end: max.at.end };
        let ir::ExprKind::Int(n) = max.kind else {
            return Err(Diag::new(at, "`max:` 后面只能直接写一个数字").hint("数组最多几个成员是它类型的一部分，要一眼看得出来。".to_string() + SHAPE));
        };
        if !(1..=i64::from(MAX_ARRAY)).contains(&n) {
            return Err(Diag::new(at, format!("`max:` 要在 1 到 {MAX_ARRAY} 之间")).hint(SHAPE));
        }
        match stdlib::collected(&recv.ty, n) {
            Some(ty) => Ok(ty),
            None => Err(match &recv.ty {
                Ty::Seq(item) => Diag::new(call, format!("{item} 收不进数组")).hint(format!("{ITEMS}。端口表、进程表直接用 for 遍历")),
                other => Diag::new(call, format!("`.collect()` 只能用在一串值上，这里是 {other}")),
            }),
        }
    }

    /// 把实际参数对到函数的参数上，按函数声明的顺序排好。
    fn args(&mut self, f: Func, args: &[ast::Arg], call: Span) -> R<Vec<ir::Expr>> {
        let params = f.params();
        let usage = format!("写法：{}", f.usage());
        let mut slots: Vec<Option<ir::Expr>> = params.iter().map(|_| None).collect();
        for arg in args {
            let i = match &arg.name {
                Some(name) => match params.iter().position(|p| p.name == name.name) {
                    Some(i) if !params[i].named => return Err(Diag::new(name.span, format!("`{}` 这个参数直接写值，不用写名字", name.name)).hint(usage)),
                    Some(i) if slots[i].is_some() => return Err(Diag::new(name.span, format!("参数 `{}` 写了两次", name.name))),
                    Some(i) => i,
                    None => return Err(Diag::new(name.span, format!("`{}` 没有叫 `{}` 的参数", f.title(), name.name)).hint(usage)),
                },
                None => match (0..params.len()).find(|i| !params[*i].named && slots[*i].is_none()) {
                    Some(i) => i,
                    None => {
                        return Err(match (0..params.len()).find(|i| params[*i].named && slots[*i].is_none()) {
                            Some(i) => Diag::new(arg.value.span, format!("这个参数要写上名字：{}: …", params[i].name)).hint(usage),
                            None => Diag::new(arg.value.span, format!("`{}` 用不着这个参数", f.title())).hint(usage),
                        })
                    }
                },
            };
            let value = self.value(&arg.value, Some(&params[i].ty))?;
            // 要回执的地方给了别的：多半是照着没有回执的时候的写法写的。
            if params[i].ty == Ty::Change && value.ty != Ty::Change {
                let d = Diag::new(value_span(&arg.value), format!("`{}` 的第一个参数要的是一份回执（Change），这里是 {}", f.title(), value.ty));
                return Err(match &value.ty {
                    Ty::Option(_) | Ty::Result(..) => d.hint("回执还包在里面。用 match 拆开，真的改了的那一支里才有：Ok(Some(change)) => …"),
                    _ => d.hint(format!("{usage}。回执是 fs::tighten、fs::demote 真的改了以后交出来的：match fs::tighten(\"/路径\") {{ Ok(Some(change)) => Outcome::done(change, \"说明\"), Ok(None) => Outcome::nothing(\"说明\"), Err(_) => Outcome::failed(\"说明\") }}。没有回执的那几支说不了“改了”")),
                });
            }
            same(&value.ty, &params[i].ty, value_span(&arg.value), &format!("`{}` 的参数 `{}` ", f.title(), params[i].name))?;
            slots[i] = Some(value);
        }
        if let Some(i) = slots.iter().position(Option::is_none) {
            return Err(Diag::new(call, format!("`{}` 少了参数 `{}`", f.title(), params[i].name)).hint(usage));
        }
        Ok(slots.into_iter().flatten().collect())
    }

    fn binary(&mut self, op: BinOp, lhs: &ast::Expr, rhs: &ast::Expr, span: Span) -> R<(Ty, ir::ExprKind)> {
        let l = self.value(lhs, None)?;
        let r = self.value(rhs, Some(&l.ty))?;
        let symbol = op.symbol();
        let (operand, result, core) = match op {
            BinOp::Or => (Some(Ty::Bool), Ty::Bool, ir::BinOp::Or),
            BinOp::And => (Some(Ty::Bool), Ty::Bool, ir::BinOp::And),
            BinOp::Eq => (None, Ty::Bool, ir::BinOp::Eq),
            BinOp::Ne => (None, Ty::Bool, ir::BinOp::Ne),
            BinOp::Lt => (Some(Ty::Int), Ty::Bool, ir::BinOp::Lt),
            BinOp::Le => (Some(Ty::Int), Ty::Bool, ir::BinOp::Le),
            BinOp::Gt => (Some(Ty::Int), Ty::Bool, ir::BinOp::Gt),
            BinOp::Ge => (Some(Ty::Int), Ty::Bool, ir::BinOp::Ge),
            BinOp::BitOr => (Some(Ty::Int), Ty::Int, ir::BinOp::BitOr),
            BinOp::BitAnd => (Some(Ty::Int), Ty::Int, ir::BinOp::BitAnd),
            BinOp::Add => (Some(Ty::Int), Ty::Int, ir::BinOp::Add),
            BinOp::Sub => (Some(Ty::Int), Ty::Int, ir::BinOp::Sub),
            BinOp::Mul => (Some(Ty::Int), Ty::Int, ir::BinOp::Mul),
            BinOp::Div => (Some(Ty::Int), Ty::Int, ir::BinOp::Div),
            BinOp::Rem => (Some(Ty::Int), Ty::Int, ir::BinOp::Rem),
        };
        match operand {
            Some(want) => {
                for (side, got, src) in [("左边", &l.ty, lhs), ("右边", &r.ty, rhs)] {
                    if *got == want {
                        continue;
                    }
                    let d = Diag::new(src.span, format!("`{symbol}` {side}要的是 {want}，这里是 {got}"));
                    return Err(match (op, got) {
                        (BinOp::Add, Ty::Str) => d.hint("阶段一不能拼字符串。结论里的说明只能是一句写死的话"),
                        (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge, Ty::Str) => d.hint("文字不能比大小。要当数字比，先 .parse_int()"),
                        (BinOp::Or | BinOp::And, Ty::Int) => d.hint("数字不能直接当条件，写成比较：x != 0"),
                        (BinOp::BitOr | BinOp::BitAnd, Ty::Bool) => d.hint("布尔值用 && 和 ||"),
                        (_, Ty::Str) => d.hint("文字要先变成数字：.parse_int() 给出 Option<Int>"),
                        (_, Ty::Option(_)) => d.hint("这个值可能没有，先拆开：let Some(x) = … else { … };"),
                        (_, Ty::Result(..)) => d.hint("这一步可能失败，先拆开：let Ok(x) = … else { … };"),
                        (_, Ty::Param(_)) => d.hint(OPAQUE),
                        _ => d,
                    });
                }
            }
            None => {
                if l.ty != r.ty {
                    let d = Diag::new(span, format!("`{symbol}` 两边要是同一种值，这里左边是 {}，右边是 {}", l.ty, r.ty));
                    return Err(match (&l.ty, &r.ty) {
                        (Ty::Str, Ty::Int) | (Ty::Int, Ty::Str) => d.hint("文字和数字不能直接比。把数字写成字符串（\"0\"），或者先把文字 .parse_int()"),
                        (Ty::Option(_), _) | (_, Ty::Option(_)) => d.hint("Option 要先拆开：let Some(x) = … else { … };"),
                        _ => d,
                    });
                }
                match &l.ty {
                    Ty::Int | Ty::Str | Ty::Bool => {}
                    // 写了 `Eq` 的类型参数：调用的地方给的一定是上面那三种里的一种，所以比得了。
                    Ty::Param(c) if self.comparable.contains(c) => {
                        if !self.compared.contains(c) {
                            self.compared.push(*c);
                        }
                    }
                    other => {
                        let hint = match other {
                            Ty::Param(_) => NOT_EQ,
                            Ty::Def(_) => "自己定义的类型不能直接比。比它的成员（a.kind == b.kind），或者用 match 分情况",
                            _ => "Option、Result、FsError 这些用 match 或 let … else 来分情况",
                        };
                        return Err(Diag::new(span, format!("`{symbol}` 只能比 Int、Str、Bool，这里是 {other}")).hint(hint));
                    }
                }
            }
        }
        Ok((result, ir::ExprKind::Binary(core, Box::new(l), Box::new(r))))
    }

    // ── 模式 ────────────────────────────────────────────────

    /// 查一个模式能不能对上类型是 `ty` 的值，并声明它取出来的变量。
    /// `names` 记着这个模式里已经取过的名字；`in_or` 表示在“多选一”里面。
    fn pattern(&mut self, p: &ast::Pat, ty: &Ty, mutable: bool, in_or: bool, names: &mut Vec<String>) -> R<ir::Pat> {
        Ok(match &p.kind {
            PatKind::Wild if ty.once() => {
                return Err(match ty {
                    Ty::Change => Diag::new(p.span, "回执不能用 `_` 丢掉").hint("回执是一处已经做了的改动。用变量名接住它，再交代：留下写 Outcome::done(change, \"说明\")，改回去写 Outcome::reverted(change, \"说明\")"),
                    Ty::Outcome => Diag::new(p.span, "结论不能用 `_` 丢掉").hint("结论算出来就要交出去：写在最后一行，或者 return 它"),
                    _ => Diag::new(p.span, format!("这里的值是 {ty}，里面可能有一份回执，不能用 `_` 丢掉")).hint("把有回执和没有回执的情况分开写，有回执的那一支用变量名接住它，比如 Ok(Some(change)) => …, Ok(None) => …, Err(_) => …"),
                });
            }
            PatKind::Wild => ir::Pat::Wild,
            PatKind::Bind(id) => {
                if let Some(v) = ["none", "some", "ok", "err"].iter().position(|n| *n == id.name) {
                    let right = ["None", "Some(x)", "Ok(x)", "Err(e)"][v];
                    return Err(Diag::new(id.span, format!("模式里的 `{}` 是小写开头，会被当成变量名，什么值都能对上", id.name)).hint(format!("变体要大写开头：{right}")));
                }
                if in_or {
                    return Err(Diag::new(id.span, "用 `|` 连起来的模式里不能取变量").hint("每个选项只能是固定的值，比如 3306 | 5432；要取值就分成几支写"));
                }
                if names.contains(&id.name) {
                    return Err(Diag::new(id.span, format!("同一个模式里 `{}` 出现了两次", id.name)).hint("换一个名字；用不上的那个写 `_`"));
                }
                names.push(id.name.clone());
                ir::Pat::Bind(self.declare(id, ty, mutable))
            }
            PatKind::Int { value, negative } => {
                if *ty != Ty::Int {
                    return Err(pat_mismatch(p.span, ty, "一个数字"));
                }
                ir::Pat::Int(int(*value, *negative, p.span)?)
            }
            PatKind::Str(s) => {
                if *ty != Ty::Str {
                    return Err(pat_mismatch(p.span, ty, "一段文字"));
                }
                ir::Pat::Str(s.clone())
            }
            PatKind::Bool(b) => {
                if *ty != Ty::Bool {
                    return Err(pat_mismatch(p.span, ty, " true / false"));
                }
                ir::Pat::Bool(*b)
            }
            PatKind::Variant { path, args } => {
                let (v, fields, title) = match Variant::lookup(&join(path)) {
                    Some(v) => {
                        let Some(fields) = v.fields(ty) else { return Err(pat_mismatch(p.span, ty, &format!(" {} 的变体 `{}`", v.owner(), v.name()))) };
                        (v, fields, v.name().to_string())
                    }
                    // 自己定义的 enum：`Lex::Word(t)`。
                    None => {
                        let (def, k) = self.own_variant(path, span_of(path, p.span))?;
                        let title = format!("{}::{}", def.name(), def.variants()[k].name);
                        if *ty != Ty::Def(def.clone()) {
                            return Err(pat_mismatch(p.span, ty, &format!(" {} 的变体 `{title}`", def.name())));
                        }
                        (Variant::Of(k as u32), def.variants()[k].fields.clone(), title)
                    }
                };
                if args.len() != fields.len() {
                    return Err(match fields.len() {
                        0 => Diag::new(p.span, format!("`{title}` 不带成员，后面不用括号")),
                        1 => Diag::new(p.span, format!("`{title}` 带一个成员，要写成 {title}(…)")).hint("用不上里面的值就写 `_`"),
                        n => Diag::new(p.span, format!("`{title}` 带 {n} 个值，模式里却写了 {} 个", args.len())).hint("每个都要写出来，用不上的写 `_`"),
                    });
                }
                let mut subs = Vec::new();
                for (arg, field) in args.iter().zip(&fields) {
                    subs.push(self.pattern(arg, field, false, in_or, names)?);
                }
                ir::Pat::Variant(v, subs)
            }
            // struct 的模式：每个成员一个子模式。照写的先后查，照定义的先后摆。
            PatKind::Record { name, fields } => {
                let Some(def) = self.seen_type(&name.name) else { return Err(self.no_such_type(name)) };
                let Some(shape) = def.only().filter(|_| def.record()) else {
                    return Err(Diag::new(name.span, format!("`{}` 是 enum，模式要写明是哪一种情况", name.name)).hint(variants_usage(&def)));
                };
                if *ty != Ty::Def(def.clone()) {
                    return Err(pat_mismatch(p.span, ty, &format!(" {} 的模式", name.name)));
                }
                let mut slots: Vec<Option<ir::Pat>> = shape.fields.iter().map(|_| None).collect();
                for field in fields {
                    let Some(i) = shape.names.iter().position(|n| *n == field.name.name) else {
                        return Err(Diag::new(field.name.span, format!("`{}` 没有叫 `{}` 的成员", name.name, field.name.name)).hint(format!("{} 的成员：{}", name.name, shape.names.join("、"))));
                    };
                    if slots[i].is_some() {
                        return Err(Diag::new(field.name.span, format!("成员 `{}` 写了两次", field.name.name)));
                    }
                    slots[i] = Some(self.pattern(&field.pat, &shape.fields[i], false, in_or, names)?);
                }
                if let Some(i) = slots.iter().position(Option::is_none) {
                    return Err(Diag::new(p.span, format!("模式里少了成员 `{}`", shape.names[i])).hint(format!("每个成员都要写出来，用不上的写成 {}: _", shape.names[i])));
                }
                ir::Pat::Variant(Variant::Of(0), slots.into_iter().flatten().collect())
            }
            PatKind::Tuple(items) => {
                let fields: &[Ty] = match ty {
                    Ty::Tuple(fields) => fields,
                    Ty::Unit => &[],
                    _ => return Err(pat_mismatch(p.span, ty, "一个元组")),
                };
                if items.len() != fields.len() {
                    return Err(Diag::new(p.span, format!("这里的值是 {ty}，有 {} 个成员，模式里却写了 {} 个", fields.len(), items.len())).hint("每个成员都要写出来，用不上的写 `_`"));
                }
                let mut subs = Vec::new();
                for (item, field) in items.iter().zip(fields) {
                    subs.push(self.pattern(item, field, false, in_or, names)?);
                }
                ir::Pat::Tuple(subs)
            }
            PatKind::Or(alts) => {
                let mut subs = Vec::new();
                for alt in alts {
                    subs.push(self.pattern(alt, ty, false, true, names)?);
                }
                ir::Pat::Or(subs)
            }
        })
    }

    fn missing(&mut self, rows: &[&ir::Pat], ty: &Ty, span: Span) -> R<Option<String>> {
        exhaust::missing(rows, ty, &mut self.fuel).map_err(|_| Diag::new(span, "这里的模式太复杂，查不完有没有漏掉的情况").hint("拆成几层 match，每层只分一件事"))
    }
}

fn no_such_method(ty: &Ty, name: &ast::Ident) -> Diag {
    let method = name.name.as_str();
    if stdlib::field(ty, method).is_some() {
        return Diag::new(name.span, format!("`{method}` 是字段，不是方法")).hint(format!("去掉括号：.{method}"));
    }
    if matches!(method, "unwrap" | "expect" | "unwrap_or" | "unwrap_or_default" | "unwrap_or_else") {
        return Diag::new(name.span, format!("阶段一没有 `.{method}()`")).hint("没有值的时候它会崩，而检查不许崩。用 let Some(x) = … else { … }; 或 let Ok(x) = … else { … };");
    }
    if let Ty::Def(def) = ty {
        if def.only().is_some_and(|shape| def.record() && shape.names.iter().any(|n| n == method)) {
            return Diag::new(name.span, format!("`{method}` 是成员，不是方法")).hint(format!("去掉括号：.{method}"));
        }
        return Diag::new(name.span, format!("{ty} 没有 `.{method}()` 这个方法")).hint(format!("自己定义的类型不带方法。写成函数：fn {method}(x: {ty}) -> …，调用的时候写 {method}(x)"));
    }
    let d = Diag::new(name.span, format!("{ty} 没有 `.{method}()` 这个方法"));
    let methods = stdlib::methods_of(ty);
    match ty {
        Ty::Array(..) => d.hint("数组只有 .len()。取成员用下标：parts[0]；一个一个走用 for x in parts { … }"),
        Ty::Param(_) => d.hint(OPAQUE),
        _ if !methods.is_empty() => d.hint(format!("{} 能用的方法：{}", ty.head(), methods.join("、"))),
        Ty::Option(_) | Ty::Result(..) => d.hint("Option 和 Result 没有方法。用 match 或 let … else 把它拆开，再用里面的值"),
        Ty::Int => d.hint("Int 没有方法，只能做运算和比较"),
        _ => d.hint(format!("{} 没有方法", ty.head())),
    }
}

fn no_such_field(ty: &Ty, name: &ast::Ident) -> Diag {
    let field = name.name.as_str();
    if stdlib::method(ty, field).is_some() {
        return Diag::new(name.span, format!("`{field}` 是方法，要带括号")).hint(format!("写成 .{field}()"));
    }
    if let Ty::Def(def) = ty {
        return match def.only().filter(|_| def.record()) {
            Some(shape) => Diag::new(name.span, format!("{ty} 没有 `.{field}` 这个成员")).hint(format!("{ty} 的成员：{}", shape.names.join("、"))),
            None => Diag::new(name.span, format!("{ty} 是 enum，里面的值不能用点取")).hint(format!("用 match 分情况，把值拆出来：{}", variants_usage(def))),
        };
    }
    let d = Diag::new(name.span, format!("{ty} 没有 `.{field}` 这个字段"));
    let fields = stdlib::fields_of(ty);
    if matches!(ty, Ty::Param(_)) {
        d.hint(OPAQUE)
    } else if fields.is_empty() {
        d.hint("只有 host::listeners() 和 host::procs() 给出的每一项才有字段")
    } else {
        d.hint(format!("{} 的字段：{}", ty.head(), fields.join("、")))
    }
}
