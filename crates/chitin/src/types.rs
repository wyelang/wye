//! 第一层：每个表达式上写的类型都对，每个变量用在它活着的地方。
//!
//! 核心表示里类型全部写明了，所以这里不推导：由各个部分的类型算出整个表达式该是什么类型，和写着的比，不一样就拒。
//!
//! 程序自己定义的函数也在这里核对：它只收数据、只交数据；只能调用排在它前面的函数（所以没有递归）；
//! 每个函数的变量在表里占连着的一段，别的函数和程序体碰不到；把调用都展开以后，程序不会太大、套得不会太深。
//! 函数带着契约的话，契约要写得成样子：要求和参数一样多、对得上参数的类型，写的关系只提 `Int` 参数；守不守得住是第三层的事。
//!
//! 数组：成员只能是数据，最多 [`MAX_ARRAY`] 个；里面有数组的值只能放在不可变的变量里（第三层算内存、认长度都靠这一条）；
//! 下标只能用在变量上；下标越不越界是第三层的事。
//!
//! 缓冲区：放在可变变量里的数组，最多 [`MAX_BUFFER`] 个成员，只有探针里能有。它只有一种声明（一开始是空的），
//! 只有四种用法：往后加一个、改一个、按下标取一个、问现在有几个。别的地方都见不到它——不能整个当值用，
//! 不能遍历，不能整个换掉。它的类型也只出现在这几处，所以别的数组照旧最多 [`MAX_ARRAY`] 个成员。
//! 加的时候满没满、改的时候下标越不越界，是第三层的事。
//!
//! 自己定义的类型：程序带着一张类型表，第 i 个的编号就是 i，只提到排在前面的（所以不会自己套自己），成员都是数据，
//! 展开以后不太大——这几条造得出来的定义都守着（`TypeDef::new`），这里核对的是：程序里每个地方提到的定义，
//! 就是表里那个编号上的那一个；表里每个定义都用到。变体、成员按位置认，是哪个类型的看值的类型。
//!
//! 回执和修复的结论要恰好用一次：它们只出现在修复的程序体里，不进元组、一串值、可变的变量，
//! 模式里不能用 `_` 丢掉，`let … else` 对不上的那一边不能带着；每条路上恰好交代一次在 [`crate::once`] 里核对。

use wye_core::cost::{MAX_INPUT, MAX_PARAMS};
use wye_core::expand;
use wye_core::ir::{constant, BinOp, Block, Expr, ExprKind, FnContract, Iter, LocalId, Need, Pat, Program, Recur, Rel, Stmt, UnOp};
use wye_core::rules::{MAX_ARRAY, MAX_AXIOMS, MAX_AXIOM_STEPS, MAX_BUFFER, MAX_FUNCS, MAX_OUTS, MAX_RECUR_CALLS, MAX_RECUR_DEPTH, MAX_RELS};
use std::sync::Arc;

use wye_core::stdlib::{self, Func};
use wye_core::ty::{Ty, TypeDef, MAX_TUPLE, MAX_TYPES};

use crate::cover::{self, covers};
use crate::once;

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
    /// 各个函数的变量从哪个编号开始。
    starts: Vec<LocalId>,
    /// 现在核对的这一段代码：它的变量是哪一段编号；`return` 后面要什么类型；
    /// 它是第几个函数（程序体算排在所有函数后面的那一个）。
    own: std::ops::Range<LocalId>,
    ret: Ty,
    unit: usize,
    /// 第几个函数被别的函数（或者程序体）调用过。自己调用自己不算。
    called: Vec<bool>,
    /// 现在核对的这个函数里，有没有调用自己的地方。
    recursed: bool,
    /// 类型表里第几个定义被提到过。
    used: Vec<bool>,
}

pub fn check(p: &Program) -> R<()> {
    if p.funcs.len() > MAX_FUNCS {
        return Err(format!("函数超过了 {MAX_FUNCS} 个"));
    }
    let Some(starts) = p.starts() else { return Err("各个函数的变量个数和变量表对不上".into()) };
    // 程序体自己的变量排在最前面，到第一个函数的变量为止。
    let main = starts.first().copied().unwrap_or(p.locals.len() as LocalId);
    let mut cx = Cx { program: p, life: vec![Life::Unborn; p.locals.len()], live: Vec::new(), loops: 0, fuel: cover::FUEL, starts, own: 0..0, ret: Ty::Never, unit: 0, called: vec![false; p.funcs.len()], recursed: false, used: vec![false; p.types.len()] };
    type_table(p)?;
    // 缓冲区只有探针里能有：检查和修复是装进程序包的，程序包里装不下它。
    if p.uses_buffers() && !p.is_probe() {
        return Err("缓冲区只能用在探针里".into());
    }
    for (i, l) in p.locals.iter().enumerate() {
        match &l.ty {
            // 缓冲区的类型：成员是数据，最多几个可以比数组大。成员自己的类型照平常的核对。
            Ty::Array(item, max) if l.mutable => {
                if !item.is_member() || !(1..=MAX_BUFFER).contains(max) || !l.ty.fits() {
                    return Err(format!("变量 ${i}：缓冲区 {} 不成样子", l.ty));
                }
                cx.well_formed(item.member()).map_err(|e| format!("变量 ${i}：{e}"))?;
            }
            ty => cx.well_formed(ty).map_err(|e| format!("变量 ${i}：{e}"))?,
        }
    }
    // 往外面给的缓冲区里写（S26）：只有探针能，至少还得收一段文字；那几个变量紧接在文字后面，都得是缓冲区。
    if p.outs != 0 {
        if !p.is_probe() || p.params.is_empty() || p.outs as usize > MAX_OUTS || p.params.len().saturating_add(p.outs as usize) > MAX_PARAMS {
            return Err(format!("往外面给的 {} 个缓冲区里写，不成样子", p.outs));
        }
        if let Some(id) = p.out_ids().find(|id| p.buffer(*id).is_none()) {
            return Err(format!("变量 ${id} 该是外面给的缓冲区，却不是"));
        }
    }
    // 要么是检查：没有参数，给出结论；要么是修复：没有参数，给出修复的结论；要么是探针：有参数，给出数据。没有第四种。
    match (p.params.len(), &p.ret) {
        (0, Ty::Finding | Ty::Outcome) => {}
        (1..=MAX_PARAMS, t) if t.is_data() => cx.well_formed(t).map_err(|e| format!("返回类型：{e}"))?,
        (n, t) => return Err(format!("{n} 个参数、给出 {t} 的程序，不是检查，不是修复，也不是探针")),
    }
    for k in 0..p.funcs.len() {
        cx.function(k)?;
    }
    (cx.own, cx.ret, cx.unit) = (0..main, p.ret.clone(), p.funcs.len());
    for (i, max) in p.params.iter().enumerate() {
        if *max == 0 || *max > MAX_INPUT {
            return Err(format!("参数 ${i} 的上限不对"));
        }
        cx.declare(i as LocalId, &Ty::Str, false)?;
    }
    for id in p.out_ids() {
        cx.begin(id)?;
    }
    cx.block(&p.body)?;
    if p.body.ty != Ty::Never {
        want(&p.body.ty, &p.ret, "程序最后")?;
    }
    // 修复：每份回执在每条路上恰好交代一次。类型都核对过了，它靠的就是这个。
    if p.is_fix() {
        once::check(p, main as usize)?;
    }
    // 表里每个变量都恰好被声明了一次。
    if let Some(i) = cx.life.iter().position(|l| *l == Life::Unborn) {
        return Err(format!("变量 ${i} 在表里，程序里却没有声明它"));
    }
    // 每个函数都有人调用：没人调用的函数，后面算上界时走不到，等于没有核对过。
    if let Some(k) = cx.called.iter().position(|c| !c) {
        return Err(format!("第 {k} 个函数没有被调用过"));
    }
    // 每个定义都用到：程序里哪里提到了它，或者用到了的定义里有它。从后往前看一遍就够——定义只提到排在前面的。
    for i in (0..p.types.len()).rev() {
        if !cx.used[i] {
            return Err(format!("第 {i} 个类型没有用到"));
        }
        for field in p.types[i].variants().iter().flat_map(|v| &v.fields) {
            mentioned(field, &mut |d| cx.used[d.id() as usize] = true);
        }
    }
    expand::check(p).map(|_| ()).map_err(|(_, e)| e.msg)
}

/// 类型表：不太多；第 i 个的编号就是 i；每个定义的成员本身成样子，提到的定义就是表里排在它前面的那一个。
fn type_table(p: &Program) -> R<()> {
    if p.types.len() > MAX_TYPES {
        return Err(format!("自己定义的类型超过了 {MAX_TYPES} 种"));
    }
    for (i, def) in p.types.iter().enumerate() {
        if def.id() as usize != i {
            return Err(format!("类型表里的第 {i} 个类型，编号却是 {}", def.id()));
        }
        // 只看排在前面的那一段：提到的定义得是那里面的。
        for field in def.variants().iter().flat_map(|v| &v.fields) {
            shaped(field, &p.types[..i]).map_err(|e| format!("第 {i} 个类型的成员：{e}"))?;
        }
    }
    Ok(())
}

/// 类型里提到的每个自己定义的类型（只看这个类型自己写着的，不往定义里面走）。
fn mentioned(t: &Ty, f: &mut dyn FnMut(&Arc<TypeDef>)) {
    match t {
        Ty::Def(d) => f(d),
        Ty::Option(t) | Ty::Seq(t) | Ty::Array(t, _) => mentioned(t, f),
        Ty::Result(t, e) => {
            mentioned(t, f);
            mentioned(e, f);
        }
        Ty::Tuple(items) => items.iter().for_each(|t| mentioned(t, f)),
        Ty::Int | Ty::Bool | Ty::Str | Ty::Unit | Ty::Never | Ty::Finding | Ty::Outcome | Ty::Change | Ty::FsError | Ty::Listener | Ty::Proc | Ty::Byte | Ty::Param(_) => {}
    }
}

/// 一个值的类型：不太大，元组是 2 到 8 个成员，里面没有 `Never`；数组的成员是数据，最多几个在 1 到 [`MAX_ARRAY`] 之间；
/// 提到的自己定义的类型，就是 `types` 里那个编号上的那一个。
fn shaped(t: &Ty, types: &[Arc<TypeDef>]) -> R<()> {
    fn parts(t: &Ty, types: &[Arc<TypeDef>]) -> R<()> {
        match t {
            Ty::Never => Err("值的类型里不能有 Never".into()),
            Ty::Tuple(items) if !(2..=MAX_TUPLE).contains(&items.len()) => Err(format!("元组有 {} 个成员", items.len())),
            // 回执和结论只能一份一份地拿在变量里：放进元组、一串值里，就看不住“恰好用一次”了。
            Ty::Tuple(items) if items.iter().any(Ty::once) => Err(format!("元组 {t} 里放着回执或者结论")),
            Ty::Seq(item) if item.once() => Err(format!("一串值 {t} 里放着回执或者结论")),
            Ty::Tuple(items) => items.iter().try_for_each(|t| parts(t, types)),
            Ty::Option(t) | Ty::Seq(t) => parts(t, types),
            Ty::Array(item, max) if !item.is_data() || !(1..=MAX_ARRAY).contains(max) => Err(format!("数组 {t} 不成样子")),
            Ty::Array(item, _) => parts(item, types),
            Ty::Result(t, e) => parts(t, types).and_then(|()| parts(e, types)),
            // 是不是同一个定义，比的是编号和每种情况的成员（一路比到底；定义展开以后不大，比得完）。
            Ty::Def(d) => match types.get(d.id() as usize) {
                Some(listed) if Arc::ptr_eq(listed, d) || listed == d => Ok(()),
                _ => Err(format!("类型表里没有 {t} 这个定义")),
            },
            Ty::Int | Ty::Bool | Ty::Str | Ty::Unit | Ty::Finding | Ty::Outcome | Ty::Change | Ty::FsError | Ty::Listener | Ty::Proc => Ok(()),
            // 字节不是一种值：它只当缓冲区的成员，在变量表那里核对。
            Ty::Byte => Err("Byte 只能当缓冲区的成员".into()),
            // 泛型是写程序那一侧的事，到这里每个函数的类型都该是定了的。
            Ty::Param(_) => Err(format!("类型里还留着类型参数 {t}")),
        }
    }
    if t.fits() {
        parts(t, types)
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
    /// 程序里写着的一个类型：成样子，提到的定义都在类型表里；顺手记下用到了哪几个定义。
    fn well_formed(&mut self, t: &Ty) -> R<()> {
        shaped(t, &self.program.types)?;
        let used = &mut self.used;
        mentioned(t, &mut |d| used[d.id() as usize] = true);
        Ok(())
    }

    /// 第 `k` 个函数：头几个变量是参数，收的和交的都只能是数据。
    fn function(&mut self, k: usize) -> R<()> {
        let (f, start) = (&self.program.funcs[k], self.starts[k]);
        if f.params as usize > MAX_PARAMS {
            return Err(format!("第 {k} 个函数的参数超过了 {MAX_PARAMS} 个"));
        }
        self.well_formed(&f.ret).map_err(|e| format!("第 {k} 个函数的返回类型：{e}"))?;
        if !f.ret.is_data() {
            return Err(format!("第 {k} 个函数交出来的是 {}，不是数据", f.ret));
        }
        // `starts` 算出来了，说明这一段在表里面。
        (self.own, self.ret, self.unit) = (start..start + f.locals, f.ret.clone(), k);
        for id in start..start + f.params {
            // 借来的缓冲区（S26）：成员、大小在变量表那里核对过了。收它的函数一定带着契约：只单独核对一次，
            // 里面只当它“有 0 到最多几个成员”，所以不会在调用的地方接进去走。
            if self.program.buffer(id).is_some() {
                if f.contract.is_none() {
                    return Err(format!("第 {k} 个函数收一个缓冲区，却没有契约"));
                }
                self.begin(id)?;
                continue;
            }
            let ty = &self.program.locals[id as usize].ty;
            if !ty.is_data() {
                return Err(format!("第 {k} 个函数的参数是 {ty}，不是数据"));
            }
            self.declare(id, ty, false)?;
        }
        if let Some(c) = &f.contract {
            self.contract(k, c)?;
        }
        if f.outside.is_some() {
            if f.recur.is_some() {
                return Err(format!("第 {k} 个函数是公理，却写着它会调用自己"));
            }
            self.outside(k)?;
            self.leave(0);
            return Ok(());
        }
        if let Some(recur) = &f.recur {
            self.recur(k, recur)?;
        }
        self.recursed = false;
        self.block(&f.body)?;
        if f.body.ty != Ty::Never {
            want(&f.body.ty, &f.ret, "函数最后")?;
        }
        // 参数也到头了：这个函数的变量，别处一个都用不了。
        self.leave(0);
        if let Some(recur) = &f.recur {
            // 写了就要用到：一个程序只有一种写法。
            if !self.recursed {
                return Err(format!("第 {k} 个函数写着会调用自己，函数体里却没有调用"));
            }
            // 次数用完以后交出的值：照平常的办法核对它的类型。这时候一个变量都不在，它也用不了变量。
            self.value(&recur.otherwise)?;
            want(&recur.otherwise.ty, &f.ret, "次数用完以后交出的值")?;
        }
        Ok(())
    }

    /// 第 `k` 个函数会调用自己：写明的那两样成不成样子。
    ///
    /// 只能在探针里（程序包里装不下它）；深度是一个 `Int` 参数，契约里写着它的范围，从不小于 0 的数到不超过
    /// [`MAX_RECUR_DEPTH`] 的数——执行的一方照这个范围里有几个数留栈；次数在 1 到 [`MAX_RECUR_CALLS`] 之间；
    /// 次数用完以后交出的值是写死的（算它用不着任何别的东西，也不会出错）。
    /// 每一处调用自己给的深度都在变小，是在调用的地方核对的（见 `ExprKind::Invoke`）。
    fn recur(&self, k: usize, recur: &Recur) -> R<()> {
        let p = self.program;
        let f = &p.funcs[k];
        if !p.is_probe() {
            return Err("调用自己的函数只能用在探针里".into());
        }
        if recur.depth >= f.params {
            return Err(format!("第 {k} 个函数的深度不是它的参数"));
        }
        match f.depths() {
            Some((_, hi)) if hi <= MAX_RECUR_DEPTH => {}
            _ => return Err(format!("第 {k} 个函数会调用自己，深度的范围却没有写、或者写得不对")),
        }
        if recur.calls == 0 || recur.calls > MAX_RECUR_CALLS {
            return Err(format!("第 {k} 个函数会调用自己，最多走几遍写得不对"));
        }
        if !constant(&recur.otherwise) {
            return Err(format!("第 {k} 个函数次数用完以后交出的值不是写死的"));
        }
        Ok(())
    }

    /// 第 `k` 个函数是一条公理：函数体在程序外面，这里只有契约。
    ///
    /// 它只能在探针里（节点上没有外面的代码）；一定带着契约，调用的地方照契约来；没有自己的变量、没有函数体；
    /// 交出来的值里有文字的话，最长多少一定写着（后面几层照这个数算，执行的一方照这个数量）；没有文字就不许写；
    /// 名字只有一种写法，也不能重名——执行的一方是照名字去找外面那段代码的。
    /// （交出来的得是数据，数组不算：这一条所有的函数都一样，在前面核对过了。）
    fn outside(&self, k: usize) -> R<()> {
        let p = self.program;
        let f = &p.funcs[k];
        let Some(outside) = f.outside else { return Ok(()) };
        if !p.is_probe() {
            return Err("公理只能用在探针里".into());
        }
        if p.axioms().count() > MAX_AXIOMS {
            return Err(format!("公理超过了 {MAX_AXIOMS} 条"));
        }
        if f.contract.is_none() {
            return Err(format!("第 {k} 个函数是公理，却没有契约"));
        }
        if f.locals != f.params || !f.body.stmts.is_empty() || f.body.tail.is_some() || f.body.ty != Ty::Unit {
            return Err(format!("第 {k} 个函数是公理，却带着函数体"));
        }
        match outside.max {
            None if f.ret.has_text() => return Err(format!("第 {k} 个函数是公理，交出来的 {} 里有文字，却没有写最长多少", f.ret)),
            Some(_) if !f.ret.has_text() => return Err(format!("第 {k} 个函数是公理，交出来的 {} 里没有文字，却写了最长多少", f.ret)),
            Some(max) if max == 0 || max > MAX_INPUT => return Err(format!("第 {k} 个函数是公理，交出来的文字最长多少写得不对")),
            _ => {}
        }
        if outside.steps == 0 || outside.steps > MAX_AXIOM_STEPS {
            return Err(format!("第 {k} 个函数是公理，调用一次记的步数不对"));
        }
        wye_core::rules::axiom_name(&f.name).map_err(|e| e.msg)?;
        if p.funcs[..k].iter().any(|g| g.outside.is_some() && g.name == f.name) {
            return Err(format!("有两条公理都叫 {}", f.name));
        }
        // 外面的代码不认识程序自己定义的类型：公理收的、交的里面都不能有。
        let start = self.starts[k] as usize;
        if f.ret.has_def() || p.locals[start..start + f.params as usize].iter().any(|l| l.ty.has_def()) {
            return Err(format!("第 {k} 个函数是公理，收的或者交的里面有自己定义的类型"));
        }
        Ok(())
    }

    /// 第 `k` 个函数的契约写得成不成样子。
    ///
    /// 带契约的函数单独核对，看不到调用的地方：所以有文字的参数必须写明最长多少。
    /// 范围不能是空的，也不能是整个 `Int`；整个契约不能什么都没说——那样的函数该写成不带契约的，一个程序只有一种写法。
    fn contract(&self, k: usize, c: &FnContract) -> R<()> {
        let (f, start) = (&self.program.funcs[k], self.starts[k]);
        if c.needs.len() != f.params as usize {
            return Err(format!("第 {k} 个函数的契约里，对参数的要求和参数不一样多"));
        }
        let whole = |lo: i64, hi: i64| lo == i64::MIN && hi == i64::MAX;
        let mut said = c.ensures.is_some() || c.relational();
        if c.relations.len() > MAX_RELS || c.promises.len() > MAX_RELS {
            return Err(format!("第 {k} 个函数的契约里写的关系太多"));
        }
        if !c.promises.is_empty() && f.ret != Ty::Int {
            return Err(format!("第 {k} 个函数的契约里，对结果的保证不成样子"));
        }
        // 关系只有一种写法：参数按先后排、一个只出现一次、系数不是 0。只提到一个数的不算关系——那是范围，写在别处。
        let relation = |rel: &Rel, on_result: bool| {
            let in_order = rel.terms.windows(2).all(|pair| pair[0].0 < pair[1].0);
            let on_ints = rel.terms.iter().all(|(i, coef)| *coef != 0 && *i < f.params && self.program.locals.get((start + *i) as usize).is_some_and(|l| l.ty == Ty::Int));
            let enough = if on_result { rel.result != 0 && !rel.terms.is_empty() } else { rel.result == 0 && rel.terms.len() >= 2 };
            in_order && on_ints && enough
        };
        if !c.relations.iter().all(|rel| relation(rel, false)) || !c.promises.iter().all(|rel| relation(rel, true)) {
            return Err(format!("第 {k} 个函数的契约里，有一条关系不成样子"));
        }
        for (id, need) in (start..).zip(&c.needs) {
            let ty = &self.program.locals[id as usize].ty;
            // 参数是借来的缓冲区，和契约里写着“缓冲区”，是一回事：少了哪一边都不行。
            if self.program.buffer(id).is_some() != (*need == Need::Buffer) {
                return Err(format!("第 {k} 个函数的契约里，对参数 ${id} 的要求不成样子"));
            }
            match need {
                Need::Buffer => {}
                Need::Any if ty.has_text() => return Err(format!("第 {k} 个函数带着契约，参数 ${id} 里有文字，却没有写最长多少")),
                Need::Any => continue,
                Need::Within(lo, hi) if *ty == Ty::Int && lo <= hi && !whole(*lo, *hi) => {}
                Need::Max(max) if ty.has_text() && (1..=MAX_INPUT).contains(max) => {}
                Need::Within(..) | Need::Max(_) => return Err(format!("第 {k} 个函数的契约里，对参数 ${id} 的要求不成样子")),
            }
            said = true;
        }
        match c.ensures {
            Some(p) if f.ret != Ty::Int || p.lo > p.hi || whole(p.lo, p.hi) => Err(format!("第 {k} 个函数的契约里，对结果的保证不成样子")),
            // 公理一定带着契约，哪怕什么都没说。
            _ if !said && f.outside.is_none() => Err(format!("第 {k} 个函数的契约什么都没有说")),
            _ => Ok(()),
        }
    }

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
        if !self.own.contains(&id) {
            return Err(format!("变量 ${id} 不是这一段代码的"));
        }
        want(&l.ty, ty, &format!("变量 ${id} "))?;
        if l.mutable && !plain {
            return Err(format!("变量 ${id} 不能是可变的"));
        }
        // 回执、结论拿到就不变；它们也只在修复的程序体里——恰好用一次只在那里核对。
        if l.ty.once() && (l.mutable || !self.in_fix_body()) {
            return Err(format!("变量 ${id} 里有回执或者结论，它只能是修复的程序体里不可变的变量"));
        }
        // 数组造出来就不变，放它的变量也不能变：第三层拿变量当它的长度用，算内存时一个变量只算一份。
        if l.mutable && l.ty.has_array() {
            return Err(format!("变量 ${id} 里有数组，不能是可变的"));
        }
        self.life[id as usize] = Life::Live;
        self.live.push(id);
        Ok(())
    }

    /// 现在核对的是不是修复自己的程序体。回执和结论只能在这里。
    fn in_fix_body(&self) -> bool {
        self.program.is_fix() && self.unit == self.program.funcs.len()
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

    /// 声明一个缓冲区：`let mut xs: [T; max N] = [];`。只有这一种声明，一开始总是空的。
    fn buffer(&mut self, id: LocalId, init: &Expr) -> R<()> {
        let Some(l) = self.program.locals.get(id as usize) else { return Err(format!("没有变量 ${id}")) };
        if !matches!(&init.kind, ExprKind::Array(items) if items.is_empty()) || init.ty != l.ty {
            return Err(format!("缓冲区 ${id} 一开始不是空的"));
        }
        self.begin(id)
    }

    /// 缓冲区 `id` 从这里起能用：自己声明的，或者是函数借来的参数。
    fn begin(&mut self, id: LocalId) -> R<()> {
        if self.life[id as usize] != Life::Unborn {
            return Err(format!("变量 ${id} 声明了两次"));
        }
        if !self.own.contains(&id) {
            return Err(format!("变量 ${id} 不是这一段代码的"));
        }
        self.life[id as usize] = Life::Live;
        self.live.push(id);
        Ok(())
    }

    /// 活着的缓冲区 `id` 里放进去、取出来的是什么（成员是字节的，是 `Int`）。
    fn held(&self, id: LocalId, what: &str) -> R<&Ty> {
        self.local(id)?;
        match self.program.buffer(id) {
            Some((item, _)) => Ok(item.member()),
            None => Err(format!("{what}用在了不是缓冲区的变量 ${id} 上")),
        }
    }

    fn stmt(&mut self, s: &Stmt) -> R<()> {
        match s {
            Stmt::Let { pat: Pat::Bind(id), init, else_: None } if self.program.buffer(*id).is_some() => self.buffer(*id, init),
            Stmt::Let { pat, init, else_ } => {
                self.value(init)?;
                // else 里看不到这个 let 声明的变量：先查 else，再声明。
                if let Some(b) = else_ {
                    self.block(b)?;
                    want(&b.ty, &Ty::Never, "let 的 else ")?;
                }
                self.pat(pat, &init.ty, true, false)?;
                // 对不上的时候走 else，那里拿不到这个值：它里面不能带着回执。
                if else_.is_some() && !once::complement_clean(pat, &init.ty) {
                    return Err("let … else 对不上的那一边可能带着回执".into());
                }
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
                            Ty::Seq(item) | Ty::Array(item, _) => (**item).clone(),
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
                // 缓冲区不能整个换掉：第三层是一句一句跟着它的长度走的。
                if l.is_buffer() {
                    return Err(format!("缓冲区 ${local} 不能整个换掉"));
                }
                want(&value.ty, &l.ty, "赋值")
            }
            Stmt::Push { local, value } => {
                self.value(value)?;
                want(&value.ty, self.held(*local, "push ")?, "往缓冲区里加的")
            }
            Stmt::Put { local, index, value } => {
                self.typed(index, &Ty::Int, "下标")?;
                self.value(value)?;
                want(&value.ty, self.held(*local, "改成员")?, "改成的")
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
        if ty.once() && !self.in_fix_body() {
            return Err(format!("{ty} 只能出现在修复的程序体里"));
        }
        if ty == Ty::Never {
            Ok(())
        } else {
            self.well_formed(&ty)
        }
    }

    /// 由各个部分的类型，算出这个表达式该是什么类型。
    fn kind(&mut self, e: &Expr) -> R<Ty> {
        Ok(match &e.kind {
            ExprKind::Int(_) => Ty::Int,
            ExprKind::Str(_) => Ty::Str,
            ExprKind::Bool(_) => Ty::Bool,
            // 缓冲区不能整个当值用：它只在下面那一处（问长度）和下标、push、改成员里出现。
            ExprKind::Local(id) if self.program.buffer(*id).is_some() => return Err(format!("缓冲区 ${id} 不能整个拿来用")),
            ExprKind::Lend(id) => return Err(format!("缓冲区 ${id} 只能借给一次函数调用")),
            ExprKind::Local(id) => self.local(*id)?.ty.clone(),
            // 缓冲区现在有几个成员。
            ExprKind::Call(Func::ArrayLen, args) if matches!(args.as_slice(), [Expr { kind: ExprKind::Local(id), .. }] if self.program.buffer(*id).is_some()) => {
                let [Expr { kind: ExprKind::Local(id), ty, .. }] = args.as_slice() else { return Err("len 的接收者不对".into()) };
                want(ty, &self.local(*id)?.ty, "缓冲区上写的类型不对：")?;
                Ty::Int
            }
            ExprKind::Call(f, args) => {
                // 动手的函数和修复的结论只有修复里能用；检查的结论修复里不能用。
                if f.fix_only() && !self.program.is_fix() {
                    return Err(format!("只有修复里能用 {}", f.name()));
                }
                if self.program.is_fix() && f.concludes() && !f.fix_only() {
                    return Err(format!("修复里不能用 {}", f.name()));
                }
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
                match (f, recv, args) {
                    // 收成数组：最多几个只能直接写成数字，它就是交出来的类型里的那个数。
                    (Func::SeqCollect, Some(recv), [Expr { kind: ExprKind::Int(max), .. }]) => match stdlib::collected(recv, *max) {
                        Some(ty) => ty,
                        None => return Err(format!("{recv} 收不成最多 {max} 个成员的数组")),
                    },
                    (Func::SeqCollect, ..) => return Err("collect 的 max 只能直接写成一个数字".into()),
                    _ => f.ret(recv),
                }
            }
            ExprKind::Array(items) => {
                items.iter().try_for_each(|i| self.value(i))?;
                let Some(first) = items.first() else { return Err("数组里一个成员都没有".into()) };
                if items.len() > MAX_ARRAY as usize {
                    return Err(format!("数组的成员超过了 {MAX_ARRAY} 个"));
                }
                if !first.ty.is_data() {
                    return Err(format!("数组的成员是 {}，不是数据", first.ty));
                }
                for i in items {
                    want(&i.ty, &first.ty, "数组的成员")?;
                }
                Ty::array(first.ty.clone(), items.len() as u32)
            }
            ExprKind::Index(id, index) => {
                let l = self.local(*id)?;
                let item = match &l.ty {
                    Ty::Array(item, _) => item.member().clone(),
                    // 文字的第几个字节。第三层核对“够不够长”的时候，这个变量就代表它里面文字的长度：它不能是会变的。
                    Ty::Str if !l.mutable => Ty::Int,
                    Ty::Str => return Err("下标用在了可变的文字变量上".into()),
                    other => return Err(format!("下标用在了 {other} 上")),
                };
                self.typed(index, &Ty::Int, "下标")?;
                item
            }
            ExprKind::Invoke(k, args) => {
                let k = *k as usize;
                // 只能调用排在前面的：函数之间不会绕成圈。要递归只有一种：写明了最深几层、最多几次的函数调用自己。
                let own = k == self.unit && self.program.funcs.get(k).is_some_and(|f| f.recur.is_some());
                if k >= self.unit && !own {
                    return Err(format!("这里调用不了第 {k} 个函数：只能调用排在前面的"));
                }
                let (f, start) = (&self.program.funcs[k], self.starts[k] as usize);
                if f.params as usize != args.len() {
                    return Err(format!("第 {k} 个函数的参数个数不对"));
                }
                for (i, (param, a)) in self.program.locals[start..].iter().zip(args).enumerate() {
                    if param.is_buffer() {
                        // 借一个缓冲区给它：只能写成“借”，借的得是活着的、一模一样的缓冲区，一次调用里不借两回——
                        // 两个参数指着同一个缓冲区的话，往一个里加，另一个的长度也变了，函数里核对的就不作数了。
                        let ExprKind::Lend(id) = &a.kind else { return Err(format!("第 {k} 个函数的第 {i} 个参数要借一个缓冲区")) };
                        self.held(*id, "借")?;
                        want(&self.program.locals[*id as usize].ty, &param.ty, "借出去的缓冲区")?;
                        if args[..i].iter().any(|b| b.kind == a.kind) {
                            return Err(format!("缓冲区 ${id} 在一次调用里借了两回"));
                        }
                    } else {
                        self.value(a)?;
                    }
                    want(&a.ty, &param.ty, "函数的参数")?;
                }
                match f.recur.as_ref().filter(|_| own) {
                    // 调用自己：深度那个位置上给的，得是“自己的那个参数减一个正的数字”——参数不可变，所以它一定比这一层的小。
                    // 它不小于下限，是第三层照平常核对契约的办法看的。
                    Some(recur) => {
                        let mine = start as LocalId + recur.depth;
                        let lower = matches!(args.get(recur.depth as usize).map(|a| &a.kind), Some(ExprKind::Binary(BinOp::Sub, a, b)) if a.kind == ExprKind::Local(mine) && matches!(b.kind, ExprKind::Int(n) if n >= 1));
                        if !lower {
                            return Err(format!("第 {k} 个函数调用自己的时候，给的深度不是“自己的深度减一个正的数字”"));
                        }
                        self.recursed = true;
                    }
                    None => self.called[k] = true,
                }
                f.ret.clone()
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
                // 自己定义的类型只有 struct（只有一种情况的）能按成员取，取第几个、是什么类型，看它的定义。
                match f.of(&inner.ty) {
                    Some(ty) => ty,
                    None => return Err(format!("{} 没有字段 {}", inner.ty, f.name())),
                }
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
                let ret = self.ret.clone();
                self.typed(inner, &ret, "return ")?;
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
            Pat::Wild if ty.once() => Err(format!("模式里用 `_` 丢掉了一个 {ty}")),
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
