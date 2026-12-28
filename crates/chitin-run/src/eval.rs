//! 照着核心表示的结构一步一步做，每做一步记一步账。

use std::rc::Rc;

use wye_core::cost::{self, GRAIN, MAX_FILES, MAX_FILE_NAME, MAX_LISTENERS, MAX_NAME, MAX_PID, MAX_PROCS, SYSTEM};
use wye_core::ir::{BinOp, Block, Expr, ExprKind, FnContract, Function, Iter, LocalId, Outside, Pat, Program, Stmt, UnOp};
use wye_core::rules::MAX_ARRAY;
use wye_core::stdlib::{Field, Func, Need, Variant};
use wye_core::ty::Ty;

use crate::system::{Change, FsFail, Hands, Listener, Proc, System};
use crate::value::{Seq, Text, Value};
use crate::{Axioms, Datum, Filled, Finding, Fixed, Outcome, Ran, Stop};

/// 不往下走了：离开循环、给出结论，或者停下。
enum Exit<'p> {
    Break,
    Continue,
    Return(Value<'p>),
    Stop(Stop),
}

type R<'p, T> = Result<T, Exit<'p>>;

/// 类型核对过的程序里不会出现的情况。
fn broken<'p, T>(what: &'static str) -> R<'p, T> {
    Err(Exit::Stop(Stop::Broken(what)))
}

/// 解释器手里的系统。执行检查和探针时只能看；执行修复时另外能动手。
enum Sys<'s> {
    Look(&'s dyn System),
    Act(&'s mut dyn Hands),
}

impl Sys<'_> {
    fn look(&self) -> &dyn System {
        match self {
            Sys::Look(system) => *system,
            Sys::Act(hands) => hands.look(),
        }
    }
}

/// 一个缓冲区里现在的东西。成员是字节的，一个就占一个字节；别的一个成员一个 `Value`。
#[derive(Clone)]
enum Items<'p> {
    Values(Vec<Value<'p>>),
    Bytes(Vec<u8>),
}

impl<'p> Items<'p> {
    fn empty(item: &Ty) -> Self {
        if *item == Ty::Byte { Items::Bytes(Vec::new()) } else { Items::Values(Vec::new()) }
    }

    fn len(&self) -> usize {
        match self {
            Items::Values(all) => all.len(),
            Items::Bytes(all) => all.len(),
        }
    }

    fn get(&self, i: i64) -> R<'p, Value<'p>> {
        let i = usize::try_from(i).ok();
        let found = match self {
            Items::Values(all) => i.and_then(|i| all.get(i)).cloned(),
            Items::Bytes(all) => i.and_then(|i| all.get(i)).map(|b| Value::Int(i64::from(*b))),
        };
        found.map_or_else(|| broken("下标越界"), Ok)
    }

    /// 往后加一个，最多 `max` 个。几丁核对过这时候还没满、放进字节里的数在 0 到 255 里；
    /// 这里还是看一眼，万一核对错了，也只是停下，不会放到外面去。
    fn push(&mut self, v: Value<'p>, max: usize) -> R<'p, ()> {
        fn add<T>(all: &mut Vec<T>, v: T, max: usize) {
            if all.len() == all.capacity() {
                all.reserve_exact(room(all.len(), max));
            }
            all.push(v);
        }
        if self.len() >= max {
            return broken("缓冲区满了");
        }
        match self {
            Items::Values(all) => add(all, v, max),
            Items::Bytes(all) => add(all, one_byte(&v)?, max),
        }
        Ok(())
    }

    /// 改的只能是已经放进去的成员：几丁核对过，这里再看一眼。
    fn put(&mut self, i: i64, v: Value<'p>) -> R<'p, ()> {
        let i = usize::try_from(i).ok();
        match self {
            Items::Values(all) => match i.and_then(|i| all.get_mut(i)) {
                Some(slot) => *slot = v,
                None => return broken("下标越界"),
            },
            Items::Bytes(all) => match i.and_then(|i| all.get_mut(i)) {
                Some(slot) => *slot = one_byte(&v)?,
                None => return broken("下标越界"),
            },
        }
        Ok(())
    }

    fn hand_out(self) -> Option<Filled> {
        Some(match self {
            Items::Values(all) => Filled::Items(all.iter().map(datum).collect::<Option<_>>()?),
            Items::Bytes(all) => Filled::Bytes(all),
        })
    }
}

fn one_byte<'p>(v: &Value<'p>) -> R<'p, u8> {
    match v {
        Value::Int(n) => u8::try_from(*n).or_else(|_| broken("放进字节里的数不在 0 到 255 里")),
        _ => broken("放进字节里的不是数"),
    }
}

struct Vm<'p, 's> {
    program: &'p Program,
    system: Sys<'s>,
    locals: Vec<Option<Value<'p>>>,
    /// 缓冲区（S24）：放在可变变量里、能往后加的数组。它不是一个值（不能整个拿来用），所以不放在 `locals` 里，
    /// 另外按变量的编号放着；`let mut xs: [T; max N] = [];` 走到了才有。
    buffers: Vec<Option<Items<'p>>>,
    steps: u64,
    max_steps: u64,
    /// 实际读进来的字节数。
    bytes: u64,
    /// 各次读取的 `max:` 加起来：和契约里的预算比的是它，不是实际读了多少。
    /// 数组占的那一份一开始就记在里面（照程序里写着的类型算，和几丁算的是同一个数）。
    booked: u64,
    max_bytes: u64,
    /// 两张表整次检查只取一次：前后看到的是同一份，也不会在循环里反复去取。
    listeners: Option<Rc<[Listener]>>,
    procs: Option<Rc<[Proc]>>,
    /// 各个函数的变量从哪个编号开始。
    starts: Vec<LocalId>,
    /// 现在在第几个函数里（程序体算排在所有函数后面的那一个）。只能调用排在前面的，或者——写明了的函数——调用自己：
    /// 几丁核对过，这里再看一眼，所以就算几丁有错，也不会一层层调用到栈用光。
    unit: usize,
    /// 调用自己的函数（S25）：从外面调用的这一次，它的函数体还能再跑几遍。从外面每调用一次重新给足。
    left: Vec<u64>,
    /// 这一次执行里做了的改动，按先后。修复没有给出“改了”就照着它倒着改回去。
    journal: Vec<Change>,
    /// 契约里的第几个动作已经做过了。每个最多做一次：几丁核对过，这里再看一眼。
    acted: Vec<bool>,
    /// 程序外面的代码，探针用到的公理照名字在这里找。没有给就是 `None`：走到公理就停。
    axioms: Option<&'s dyn Axioms>,
}

pub fn run<'p>(program: &'p Program, system: &dyn System) -> Ran<'p> {
    // 修复不当检查跑：这里没有手，跑了也改不了，干脆不跑。
    if program.is_fix() {
        return Ran { outcome: Err(Stop::Unavailable("这是一项修复：它会改东西，只有专门执行修复的入口才执行它".into())), steps: 0, bytes: 0 };
    }
    let mut vm = Vm::new(program, Sys::Look(system));
    let outcome = match vm.body() {
        Ok(Value::Finding(f)) => Ok(f),
        Err(s) => Err(s),
        Ok(_) => Err(Stop::Broken("没有给出结论")),
    };
    Ran { outcome, steps: vm.steps, bytes: vm.bytes }
}

/// 执行一项修复。只有给出“改了”，改动才留下；给出别的结论、或者中途停下，已经做的都倒着改回去。
///
/// 结论里带着交给它的回执。几丁核对过每份回执恰好交代一次；这里再对一遍账：
/// 结论交代的，得正好是这一次做了的全部改动。对不上就当程序坏了，改回去。
pub fn fix<'p>(program: &'p Program, hands: &mut dyn Hands) -> Fixed<'p> {
    if !program.is_fix() {
        return Fixed { outcome: Err(Stop::Broken("不是修复")), steps: 0, bytes: 0, kept: Vec::new(), undone: 0, stuck: Vec::new() };
    }
    let (outcome, steps, bytes, journal) = {
        let mut vm = Vm::new(program, Sys::Act(&mut *hands));
        let outcome = match vm.body() {
            Ok(Value::Outcome(o, receipts)) if receipts == vm.all_changes() => Ok(o),
            Ok(Value::Outcome(..)) => Err(Stop::Broken("结论交代的回执和做了的改动对不上")),
            Err(s) => Err(s),
            Ok(_) => Err(Stop::Broken("没有给出结论")),
        };
        (outcome, vm.steps, vm.bytes, std::mem::take(&mut vm.journal))
    };
    if let Ok(Outcome::Done(_)) = outcome {
        return Fixed { outcome, steps, bytes, kept: journal, undone: 0, stuck: Vec::new() };
    }
    let stuck = undo(hands, &journal);
    Fixed { outcome, steps, bytes, kept: Vec::new(), undone: journal.len() - stuck.len(), stuck }
}

/// 把改动改回去，后做的先改回去。交回来的是没能改回去的，和为什么。
pub fn undo(hands: &mut dyn Hands, changes: &[Change]) -> Vec<(Change, String)> {
    changes.iter().rev().filter_map(|c| hands.restore(c).err().map(|why| (c.clone(), why))).collect()
}

/// 拿这几段文字调用一个探针。它往外面给的缓冲区里写的，跟着结果一起交出来；没有结果就什么都不交。
pub fn call(program: &Program, inputs: &[&str], system: &dyn System, axioms: Option<&dyn Axioms>) -> (Result<(Datum, Vec<Filled>), Stop>, u64) {
    let mut vm = Vm::new(program, Sys::Look(system));
    vm.axioms = axioms;
    if !program.is_probe() || inputs.len() != program.params.len() {
        return (Err(Stop::Broken("不是探针，或者给的文字的段数不对")), 0);
    }
    if inputs.iter().zip(&program.params).any(|(text, max)| text.len() as u64 > *max) {
        return (Err(Stop::InputTooLong), 0);
    }
    for (slot, text) in vm.locals.iter_mut().zip(inputs) {
        *slot = Some(Value::Str(Text::read((*text).into())));
    }
    for id in program.out_ids() {
        let (Some((item, _)), Some(slot)) = (program.buffer(id), vm.buffers.get_mut(id as usize)) else { return (Err(Stop::Broken("外面给的不是缓冲区")), 0) };
        *slot = Some(Items::empty(item));
    }
    let outcome = vm.body().and_then(|v| datum(&v).ok_or(Stop::Broken("探针给出的不是数据"))).and_then(|v| {
        let outs = program.out_ids().map(|id| vm.buffers.get_mut(id as usize).and_then(Option::take).and_then(Items::hand_out));
        Ok((v, outs.collect::<Option<Vec<_>>>().ok_or(Stop::Broken("往外写的缓冲区不见了"))?))
    });
    (outcome, vm.steps)
}

fn datum(v: &Value) -> Option<Datum> {
    Some(match v {
        Value::Int(n) => Datum::Int(*n),
        Value::Bool(b) => Datum::Bool(*b),
        Value::Str(t) => Datum::Str(t.as_str().to_string()),
        Value::Option(None) => Datum::None,
        Value::Option(Some(x)) => Datum::Some(Box::new(datum(x)?)),
        Value::Result(Ok(x)) => Datum::Ok(Box::new(datum(x)?)),
        Value::Result(Err(x)) => Datum::Err(Box::new(datum(x)?)),
        Value::Tuple(items) => Datum::Tuple(items.iter().map(datum).collect::<Option<_>>()?),
        Value::Form(k, items) => Datum::Form(*k, items.iter().map(datum).collect::<Option<_>>()?),
        Value::Unit | Value::Finding(_) | Value::Outcome(..) | Value::Change(_) | Value::FsError(_) | Value::Listener(..) | Value::Proc(..) | Value::Seq(_) | Value::Array(_) => return None,
    })
}

impl<'p, 's> Vm<'p, 's> {
    fn new(program: &'p Program, system: Sys<'s>) -> Self {
        let c = &program.contract;
        Vm {
            program,
            system,
            locals: vec![None; program.locals.len()],
            buffers: vec![None; program.locals.len()],
            steps: 0,
            max_steps: c.steps.map_or(0, |l| l.value),
            bytes: 0,
            booked: cost::array_bytes(program),
            max_bytes: c.bytes.map_or(0, |l| l.value),
            listeners: None,
            procs: None,
            starts: program.starts().unwrap_or_default(),
            unit: program.funcs.len(),
            left: vec![0; program.funcs.len()],
            journal: Vec::new(),
            acted: vec![false; c.acts().count()],
            axioms: None,
        }
    }

    /// 这一次做了的全部改动，写成回执的样子：一处一位。
    fn all_changes(&self) -> u32 {
        (1u32 << self.journal.len().min(31)) - 1
    }

    /// 从头跑到尾，得到最后那个值。
    fn body(&mut self) -> Result<Value<'p>, Stop> {
        // 数组要占多少是从程序上算出来的，一开始就记上了：预算不够就不跑。
        if self.booked > self.max_bytes {
            return Err(Stop::OutOfBytes);
        }
        match self.block(&self.program.body) {
            Ok(v) | Err(Exit::Return(v)) => Ok(v),
            Err(Exit::Stop(s)) => Err(s),
            Err(Exit::Break | Exit::Continue) => Err(Stop::Broken("离开了不存在的循环")),
        }
    }
}

/// 外面的代码交出来的一份数据，照 `ty` 这种类型读成值。不是这种类型的就是 `None`。
/// 里面的文字抄一份收下；长不长另外量（[`fits`]）。
fn typed<'p>(d: &Datum, ty: &Ty) -> Option<Value<'p>> {
    Some(match (d, ty) {
        (Datum::Int(n), Ty::Int) => Value::Int(*n),
        (Datum::Bool(b), Ty::Bool) => Value::Bool(*b),
        (Datum::Str(s), Ty::Str) => Value::Str(Text::read(s.as_str().into())),
        (Datum::None, Ty::Option(_)) => Value::Option(None),
        (Datum::Some(x), Ty::Option(t)) => Value::Option(Some(Rc::new(typed(x, t)?))),
        (Datum::Ok(x), Ty::Result(t, _)) => Value::Result(Ok(Rc::new(typed(x, t)?))),
        (Datum::Err(x), Ty::Result(_, e)) => Value::Result(Err(Rc::new(typed(x, e)?))),
        (Datum::Tuple(items), Ty::Tuple(tys)) if items.len() == tys.len() => Value::Tuple(items.iter().zip(tys).map(|(d, t)| typed(d, t)).collect::<Option<Vec<_>>>()?.into()),
        _ => return None,
    })
}

/// 外面的代码交出来的数据里，每一段文字都不超过 `max` 字节。先照类型读过一遍（[`typed`]）再量：形状是对的，不会深得没边。
fn fits(d: &Datum, max: u64) -> bool {
    match d {
        Datum::Int(_) | Datum::Bool(_) | Datum::None => true,
        Datum::Str(s) => s.len() as u64 <= max,
        Datum::Some(x) | Datum::Ok(x) | Datum::Err(x) => fits(x, max),
        Datum::Tuple(items) | Datum::Form(_, items) => items.iter().all(|x| fits(x, max)),
    }
}

/// 公理保证的事，在它这一次交出来的值上成不成立：结果的范围，和结果同参数之间的每一条关系。
/// 算的时候用宽的整数；宽的也装不下就当作不成立。
fn kept(contract: Option<&FnContract>, args: &[Datum], out: &Datum) -> bool {
    let Some(c) = contract else { return false };
    let Datum::Int(result) = out else { return c.ensures.is_none() && c.promises.is_empty() };
    if c.ensures.is_some_and(|p| *result < p.lo || *result > p.hi) {
        return false;
    }
    c.promises.iter().all(|rel| {
        let mut sum = i128::from(rel.constant).checked_add(i128::from(rel.result) * i128::from(*result));
        for (i, coef) in &rel.terms {
            let Some(Datum::Int(arg)) = args.get(*i as usize) else { return false };
            sum = sum.and_then(|s| s.checked_add(i128::from(*coef) * i128::from(*arg)));
        }
        sum.is_some_and(|s| s <= 0)
    })
}

/// 缓冲区满了地方、还要往里加一个：这一次多要几个成员的地方。翻着倍要，可从不超过它最多放的个数——
/// 账是照“最多几个”记的，实际占的地方不能比这多出一截来。
fn room(len: usize, max: usize) -> usize {
    len.max(4).min(max.saturating_sub(len))
}

/// `xs.len()` 里的 `xs` 是不是缓冲区：是的话给出它的编号。
fn buffer_asked(program: &Program, args: &[Expr]) -> Option<LocalId> {
    match args {
        [Expr { kind: ExprKind::Local(id), .. }] if program.buffer(*id).is_some() => Some(*id),
        _ => None,
    }
}

/// 名字太长就截短，截在字符的边界上。
fn short(mut name: String) -> String {
    let mut end = MAX_NAME as usize;
    if name.len() > end {
        while !name.is_char_boundary(end) {
            end -= 1;
        }
        name.truncate(end);
    }
    name
}

/// 不是 UTF-8 的字节各换成一个 `?`：长度不变，所以不会比 `max:` 还长。
fn repair(raw: Vec<u8>) -> String {
    String::from_utf8(raw).unwrap_or_else(|e| {
        let raw = e.as_bytes();
        let mut out = Vec::with_capacity(raw.len());
        for part in raw.utf8_chunks() {
            out.extend_from_slice(part.valid().as_bytes());
            out.resize(out.len() + part.invalid().len(), b'?');
        }
        // 已经没有不合规的字节了，这里不会真的走到空文字。
        String::from_utf8(out).unwrap_or_default()
    })
}

impl<'p> Vm<'p, '_> {
    // ── 记账 ──────────────────────────────────────────────

    fn pay(&mut self, n: u64) -> R<'p, ()> {
        self.steps = self.steps.saturating_add(n);
        if self.steps > self.max_steps {
            // 停下的时候正好花到上限，不报一个比预算还大的数。
            self.steps = self.max_steps;
            return Err(Exit::Stop(Stop::OutOfSteps));
        }
        Ok(())
    }

    /// 调用一条公理：函数体在程序外面。
    ///
    /// 步数照公理上写的数记，先付再调用。外面的代码是信着的，可它交出来的值要照契约再看一眼——
    /// 几丁后面的核对（算术不溢出、下标不越界……）都是照着“它守契约”算的，它不守的话这一次就到此为止。
    fn outside(&mut self, f: &'p Function, outside: Outside, vals: &[Value<'p>]) -> R<'p, Value<'p>> {
        self.pay(outside.steps)?;
        let stop = |why: String| Err(Exit::Stop(Stop::Unavailable(why)));
        let Some(axioms) = self.axioms else { return stop(format!("这里没有提供公理 `{}`", f.name)) };
        let Some(args) = vals.iter().map(datum).collect::<Option<Vec<Datum>>>() else { return broken("给公理的参数不是数据") };
        let Some(out) = axioms.call(&f.name, &args) else { return stop(format!("公理 `{}` 没有给出结果", f.name)) };
        let Some(value) = typed(&out, &f.ret) else { return stop(format!("公理 `{}` 交出来的不是它说的 {}", f.name, f.ret)) };
        if !kept(f.contract.as_ref(), &args, &out) {
            return stop(format!("公理 `{}` 交出来的值不守它的保证", f.name));
        }
        // 交出来的文字最长多少也是它保证的：后面扫这段文字花的步数，是照这个数算的。
        if !fits(&out, outside.max.unwrap_or(0)) {
            return stop(format!("公理 `{}` 交出来的值不守它的保证：里面的文字比它说的最长 {} 字节还长", f.name, outside.max.unwrap_or(0)));
        }
        Ok(value)
    }

    /// 扫这么多字节的文字。先付钱，再扫。
    fn scan(&mut self, bytes: usize) -> R<'p, ()> {
        self.pay((bytes as u64).div_ceil(GRAIN))
    }

    // ── 变量和模式 ────────────────────────────────────────

    fn set(&mut self, id: LocalId, v: Value<'p>) -> R<'p, ()> {
        match self.locals.get_mut(id as usize) {
            Some(slot) => *slot = Some(v),
            None => return broken("没有这个变量"),
        }
        Ok(())
    }

    /// 拿值去对模式，对上了就把变量填好。
    fn matches(&mut self, p: &'p Pat, v: &Value<'p>) -> R<'p, bool> {
        self.pay(1)?;
        Ok(match (p, v) {
            (Pat::Wild, _) => true,
            (Pat::Bind(id), v) => {
                self.set(*id, v.clone())?;
                true
            }
            (Pat::Int(n), Value::Int(v)) => n == v,
            (Pat::Bool(b), Value::Bool(v)) => b == v,
            (Pat::Str(s), Value::Str(t)) => {
                self.scan(s.len())?;
                s == t.as_str()
            }
            // 自己定义的类型：先看是不是这一种情况，是的话各个成员对各自的模式。
            (Pat::Variant(Variant::Of(k), subs), Value::Form(tag, items)) => {
                if k != tag {
                    return Ok(false);
                }
                if subs.len() != items.len() {
                    return broken("变体的成员个数不对");
                }
                for (sub, item) in subs.iter().zip(items.iter()) {
                    if !self.matches(sub, item)? {
                        return Ok(false);
                    }
                }
                true
            }
            (Pat::Variant(variant, subs), v) => {
                let inner = match (variant, v) {
                    (Variant::Some, Value::Option(Some(x))) | (Variant::Ok, Value::Result(Ok(x))) | (Variant::Err, Value::Result(Err(x))) => Some(x),
                    (Variant::None, Value::Option(None)) => None,
                    (Variant::Some | Variant::None, Value::Option(_)) | (Variant::Ok | Variant::Err, Value::Result(_)) => return Ok(false),
                    (v, Value::FsError(e)) if *v == fs_variant(*e) => None,
                    (_, Value::FsError(_)) => return Ok(false),
                    _ => return broken("模式对不上值的类型"),
                };
                match (subs.as_slice(), inner) {
                    ([], None) => true,
                    ([sub], Some(x)) => self.matches(sub, x)?,
                    _ => return broken("变体的成员个数不对"),
                }
            }
            (Pat::Tuple(subs), Value::Unit) if subs.is_empty() => true,
            (Pat::Tuple(subs), Value::Tuple(items)) if subs.len() == items.len() => {
                for (sub, item) in subs.iter().zip(items.iter()) {
                    if !self.matches(sub, item)? {
                        return Ok(false);
                    }
                }
                true
            }
            (Pat::Or(subs), v) => {
                for sub in subs {
                    if self.matches(sub, v)? {
                        return Ok(true);
                    }
                }
                false
            }
            _ => return broken("模式对不上值的类型"),
        })
    }

    // ── 语句 ──────────────────────────────────────────────

    fn block(&mut self, b: &'p Block) -> R<'p, Value<'p>> {
        for s in &b.stmts {
            self.pay(1)?;
            self.stmt(s)?;
        }
        match &b.tail {
            Some(e) => self.expr(e),
            None => Ok(Value::Unit),
        }
    }

    fn stmt(&mut self, s: &'p Stmt) -> R<'p, ()> {
        match s {
            // 缓冲区：一开始是空的。算那个 `[]`、拿变量名去对它，各一步，和别的 let 一样收。
            Stmt::Let { pat: Pat::Bind(id), init, else_: None } if self.program.buffer(*id).is_some() => {
                let Some((item, _)) = self.program.buffer(*id) else { return broken("声明的不是缓冲区") };
                match self.expr(init)? {
                    Value::Array(items) if items.is_empty() => {}
                    _ => return broken("缓冲区一开始不是空的"),
                }
                self.pay(1)?;
                match self.buffers.get_mut(*id as usize) {
                    Some(slot) => *slot = Some(Items::empty(item)),
                    None => return broken("没有这个变量"),
                }
                Ok(())
            }
            Stmt::Push { local, value } => {
                let v = self.expr(value)?;
                let Some((_, max)) = self.program.buffer(*local) else { return broken("往不是缓冲区的东西里加") };
                let Some(Some(items)) = self.buffers.get_mut(*local as usize) else { return broken("缓冲区还没有造出来") };
                items.push(v, max as usize)
            }
            Stmt::Put { local, index, value } => {
                let i = self.int(index)?;
                let v = self.expr(value)?;
                let Some(Some(items)) = self.buffers.get_mut(*local as usize) else { return broken("缓冲区还没有造出来") };
                items.put(i, v)
            }
            Stmt::Let { pat, init, else_ } => {
                let v = self.expr(init)?;
                if self.matches(pat, &v)? {
                    return Ok(());
                }
                if let Some(b) = else_ {
                    self.block(b)?;
                }
                broken("let 的模式没有对上，又没有离开")
            }
            Stmt::Assign { local, value } => {
                let v = self.expr(value)?;
                self.set(*local, v)
            }
            Stmt::Expr(e) => self.expr(e).map(drop),
            Stmt::For { pat, iter, body, .. } => match iter {
                Iter::Range(lo, hi) => {
                    let (lo, hi) = (self.int(lo)?, self.int(hi)?);
                    self.rounds((lo..hi).map(Value::Int), pat, body)
                }
                Iter::Each(e) => {
                    let seq = match self.expr(e)? {
                        Value::Seq(seq) => seq,
                        // 数组的成员早就算好了，不用切。
                        Value::Array(items) => return self.rounds(items.iter().cloned(), pat, body),
                        _ => return broken("for 遍历的不是一串值"),
                    };
                    // 遍历一个存起来的值，要重新切一遍，再付一次钱（见价目表）。
                    if !matches!(e.kind, ExprKind::Call(Func::StrLines | Func::StrSplit, _)) {
                        self.scan(seq.bytes())?;
                    }
                    self.rounds(seq.walk(), pat, body)
                }
            },
        }
    }

    fn rounds(&mut self, items: impl Iterator<Item = Value<'p>>, pat: &'p Pat, body: &'p Block) -> R<'p, ()> {
        for item in items {
            self.pay(1)?;
            if !self.matches(pat, &item)? {
                return broken("for 的模式没有对上");
            }
            match self.block(body) {
                Ok(_) | Err(Exit::Continue) => {}
                Err(Exit::Break) => break,
                Err(other) => return Err(other),
            }
        }
        Ok(())
    }

    // ── 表达式 ────────────────────────────────────────────

    fn int(&mut self, e: &'p Expr) -> R<'p, i64> {
        match self.expr(e)? {
            Value::Int(n) => Ok(n),
            _ => broken("这里要一个整数"),
        }
    }

    fn bool(&mut self, e: &'p Expr) -> R<'p, bool> {
        match self.expr(e)? {
            Value::Bool(b) => Ok(b),
            _ => broken("这里要一个布尔值"),
        }
    }

    fn all(&mut self, items: &'p [Expr]) -> R<'p, Vec<Value<'p>>> {
        items.iter().map(|e| self.expr(e)).collect()
    }

    /// 调用一个函数（它的参数从变量 `start` 起）之前，把借给它的缓冲区从主人那里拿出来：给出（原来在哪里，要放到哪里，里面的东西）。
    /// 同一个缓冲区在一次调用里借两回的话，第二回就拿不到了——几丁核对过不会这样，万一有，也只是停下。
    #[inline(never)]
    fn lend(&mut self, start: LocalId, args: &'p [Expr]) -> R<'p, Vec<(usize, usize, Items<'p>)>> {
        let mut lent = Vec::new();
        for (to, a) in (start..).zip(args) {
            match (&a.kind, self.program.buffer(to)) {
                (ExprKind::Lend(id), Some(want)) if self.program.buffer(*id) == Some(want) => match self.buffers.get_mut(*id as usize).and_then(std::mem::take) {
                    Some(items) => lent.push((*id as usize, to as usize, items)),
                    None => return broken("借出去的缓冲区还没有造出来，或者已经借出去了"),
                },
                (ExprKind::Lend(_), _) | (_, Some(_)) => return broken("借出去的和要借的对不上"),
                _ => {}
            }
        }
        Ok(lent)
    }

    /// 函数跑完了：把借给它的缓冲区从它的参数那里拿出来。给出（该放回哪里，里面的东西）。
    #[inline(never)]
    fn take_back(&mut self, start: LocalId, args: &'p [Expr]) -> Vec<(usize, Option<Items<'p>>)> {
        let lent = (start as usize..).zip(args).filter_map(|(to, a)| if let ExprKind::Lend(id) = a.kind { Some((id as usize, to)) } else { None });
        lent.map(|(from, to)| (from, self.buffers.get_mut(to).and_then(std::mem::take))).collect()
    }

    fn expr(&mut self, e: &'p Expr) -> R<'p, Value<'p>> {
        self.pay(1)?;
        Ok(match &e.kind {
            ExprKind::Int(n) => Value::Int(*n),
            ExprKind::Str(s) => Value::Str(Text::literal(s)),
            ExprKind::Bool(b) => Value::Bool(*b),
            // 借出去的缓冲区：不是值，由调用那里把它挪过去（[`Vm::lend`]）。
            ExprKind::Lend(_) => Value::Unit,
            ExprKind::Local(id) => match self.locals.get(*id as usize) {
                Some(Some(v)) => v.clone(),
                _ => return broken("变量还没有值"),
            },
            // 缓冲区现在有几个成员。它不是一个值，不照别的参数那样先算出来；那个变量名照样算一个节点，和问数组的长度收的一样。
            ExprKind::Call(Func::ArrayLen, args) if buffer_asked(self.program, args).is_some() => {
                self.pay(1)?;
                match buffer_asked(self.program, args).and_then(|id| self.buffers.get(id as usize)) {
                    Some(Some(items)) => Value::Int(items.len() as i64),
                    _ => return broken("缓冲区还没有造出来"),
                }
            }
            ExprKind::Call(f, args) => {
                let vals = self.all(args)?;
                // 结论的说明直接从程序里拿字面量，不从算出来的值里拿：
                // `Finding` 装的是程序里的文字（`&'p str`），读进来的内容在类型上就放不进去。
                // 它是第几个参数，看标准库表（带字面量参数的函数都不是方法）。
                let said = f.params().iter().position(|p| p.literal).and_then(|i| args.get(i)).and_then(|a| match &a.kind {
                    ExprKind::Str(s) => Some(s.as_str()),
                    _ => None,
                });
                match (f, said) {
                    (Func::FindingHit, Some(s)) => Value::Finding(Finding::Hit(s)),
                    (Func::FindingSkipped, Some(s)) => Value::Finding(Finding::Skipped(s)),
                    // 这两种结论说的是“什么都没改”，不带回执。
                    (Func::OutcomeNothing, Some(s)) => Value::Outcome(Outcome::Nothing(s), 0),
                    (Func::OutcomeFailed, Some(s)) => Value::Outcome(Outcome::Failed(s), 0),
                    // 这两种要拿一份回执才给得出来：留下，或者改回去。
                    (Func::OutcomeDone | Func::OutcomeReverted, Some(s)) => match vals.first() {
                        Some(Value::Change(receipts)) if *receipts != 0 => Value::Outcome(if *f == Func::OutcomeDone { Outcome::Done(s) } else { Outcome::Reverted(s) }, *receipts),
                        _ => return broken("结论没有拿到回执"),
                    },
                    _ => self.call(*f, vals)?,
                }
            }
            ExprKind::Invoke(k, args) => {
                let k = *k as usize;
                let vals = self.all(args)?;
                let program = self.program;
                let (Some(f), Some(start)) = (program.funcs.get(k), self.starts.get(k).copied()) else { return broken("没有这个函数") };
                // 调用自己：只有写明了最深几层、最多几次的函数可以。
                let again = k == self.unit && f.recur.is_some();
                if (k >= self.unit && !again) || vals.len() != f.params as usize {
                    return broken("这个函数不能这样调用");
                }
                if let Some(outside) = f.outside {
                    return self.outside(f, outside, &vals);
                }
                let mut saved = None;
                let mut lent = Vec::new();
                if f.recur.is_none() {
                    lent = self.lend(start, args)?;
                }
                if let Some(recur) = &f.recur {
                    // 深度。几丁核对过，这里再看一眼：从外面进来的在写明的范围里；调用自己的比这一层的小、不比下限小。
                    // 这样同一时刻在跑的层数到不了写明的那个数以上，栈就是照它留的。
                    let (Some((lo, hi)), Some(Value::Int(depth))) = (f.depths(), vals.get(recur.depth as usize)) else { return broken("调用自己的函数没有深度") };
                    let below = if again {
                        match self.locals.get(start as usize + recur.depth as usize) {
                            Some(Some(Value::Int(now))) => *now,
                            _ => return broken("调用自己的函数没有深度"),
                        }
                    } else {
                        hi.saturating_add(1)
                    };
                    if *depth < lo || *depth >= below {
                        return broken("调用自己的函数，深度不在说好的范围里");
                    }
                    // 次数。从外面进来的给足；每跑一遍函数体减一；用完了函数体不跑，交出写明的那个值。
                    let Some(left) = self.left.get_mut(k) else { return broken("没有这个函数") };
                    if !again {
                        *left = recur.calls;
                    }
                    if *left == 0 {
                        return self.expr(&recur.otherwise);
                    }
                    *left -= 1;
                    // 借出去的缓冲区要在这一层的变量收起来之前拿：调用自己的时候，借出去的可能就是这一层自己借来的那一个。
                    lent = self.lend(start, args)?;
                    // 这一层的变量先收起来，里面那一层跑完再放回去：同一个函数的各层用的是同一组编号。
                    if again {
                        let own = start as usize..start as usize + f.locals as usize;
                        let (Some(locals), Some(buffers)) = (self.locals.get_mut(own.clone()), self.buffers.get_mut(own.clone())) else { return broken("没有这个变量") };
                        saved = Some((own.start, locals.iter_mut().map(std::mem::take).collect::<Vec<_>>(), buffers.iter_mut().map(std::mem::take).collect::<Vec<_>>()));
                    }
                }
                // 参数直接放进它自己的那几个变量里。借来的缓冲区已经放好了。
                for (id, v) in (start..).zip(vals) {
                    if program.buffer(id).is_none() {
                        self.set(id, v)?;
                    }
                }
                lent.into_iter().for_each(|(_, to, items)| self.buffers[to] = Some(items));
                let outer = std::mem::replace(&mut self.unit, k);
                let out = self.block(&f.body);
                self.unit = outer;
                // 借来的还回去：先从参数那里拿出来，等这一层原来的变量放回去以后，再放回主人那里。
                let back = self.take_back(start, args);
                if let Some((at, locals, buffers)) = saved {
                    for (slot, v) in self.locals.iter_mut().skip(at).zip(locals) {
                        *slot = v;
                    }
                    for (slot, v) in self.buffers.iter_mut().skip(at).zip(buffers) {
                        *slot = v;
                    }
                }
                back.into_iter().for_each(|(from, items)| self.buffers[from] = items);
                match out {
                    Ok(v) | Err(Exit::Return(v)) => v,
                    Err(Exit::Stop(s)) => return Err(Exit::Stop(s)),
                    Err(Exit::Break | Exit::Continue) => return broken("离开了不存在的循环"),
                }
            }
            ExprKind::Make(Variant::Of(k), args) => Value::Form(*k, self.all(args)?.into()),
            ExprKind::Make(v, args) => {
                let one = self.all(args)?.pop().map(Rc::new);
                match (v, one) {
                    (Variant::Some, Some(x)) => Value::Option(Some(x)),
                    (Variant::None, None) => Value::Option(None),
                    (Variant::Ok, Some(x)) => Value::Result(Ok(x)),
                    (Variant::Err, Some(x)) => Value::Result(Err(x)),
                    (v, None) => match FS_FAILS.into_iter().find(|f| fs_variant(*f) == *v) {
                        Some(f) => Value::FsError(f),
                        None => return broken("变体少了成员"),
                    },
                    _ => return broken("变体多了成员"),
                }
            }
            ExprKind::Field(inner, field) => match (field, self.expr(inner)?) {
                (Field::ListenerPort, Value::Listener(all, i)) => Value::Int(i64::from(all[i].port)),
                (Field::ListenerProcess, Value::Listener(all, i)) => Value::Str(Text::read(all[i].process.as_str().into())),
                (Field::ProcPid, Value::Proc(all, i)) => Value::Int(i64::from(all[i].pid)),
                (Field::ProcName, Value::Proc(all, i)) => Value::Str(Text::read(all[i].name.as_str().into())),
                (Field::Part(i), Value::Form(0, items)) => match items.get(*i as usize) {
                    Some(item) => item.clone(),
                    None => return broken("没有这个成员"),
                },
                _ => return broken("没有这个字段"),
            },
            ExprKind::Unary(op, inner) => match (op, self.expr(inner)?) {
                (UnOp::Not, Value::Bool(b)) => Value::Bool(!b),
                (UnOp::Neg, Value::Int(n)) => Value::Int(checked(n.checked_neg())?),
                _ => return broken("运算对不上类型"),
            },
            ExprKind::Binary(op, a, b) => self.binary(*op, a, b)?,
            ExprKind::Tuple(items) if items.is_empty() => Value::Unit,
            ExprKind::Tuple(items) => Value::Tuple(self.all(items)?.into()),
            ExprKind::Array(items) => Value::Array(self.all(items)?.into()),
            ExprKind::Index(id, index) => {
                let i = self.int(index)?;
                // 几丁核对过下标不会越界；这里还是看一眼，万一核对错了，也只是停下，不会读到别处去。
                if self.program.buffer(*id).is_some() {
                    // 缓冲区：取的只能是已经放进去的成员。
                    let Some(Some(items)) = self.buffers.get(*id as usize) else { return broken("缓冲区还没有造出来") };
                    return items.get(i);
                }
                match self.locals.get(*id as usize) {
                    Some(Some(Value::Array(items))) => match usize::try_from(i).ok().and_then(|i| items.get(i)) {
                        Some(v) => v.clone(),
                        None => return broken("下标越界"),
                    },
                    // 文字的第几个字节。
                    Some(Some(Value::Str(t))) => match t.byte(i) {
                        Some(b) => Value::Int(i64::from(b)),
                        None => return broken("下标越界"),
                    },
                    _ => return broken("下标用在了不是数组、也不是文字的东西上"),
                }
            }
            ExprKind::Block(b) => self.block(b)?,
            ExprKind::If(cond, then, other) => {
                if self.bool(cond)? {
                    self.block(then)?
                } else if let Some(other) = other {
                    self.expr(other)?
                } else {
                    Value::Unit
                }
            }
            ExprKind::Match(subject, arms) => {
                let v = self.expr(subject)?;
                for arm in arms {
                    if !self.matches(&arm.pat, &v)? {
                        continue;
                    }
                    if let Some(g) = &arm.guard {
                        if !self.bool(g)? {
                            continue;
                        }
                    }
                    return self.expr(&arm.body);
                }
                return broken("match 没有一支对得上");
            }
            ExprKind::Return(inner) => {
                let v = self.expr(inner)?;
                return Err(Exit::Return(v));
            }
            ExprKind::Break => return Err(Exit::Break),
            ExprKind::Continue => return Err(Exit::Continue),
        })
    }

    fn binary(&mut self, op: BinOp, a: &'p Expr, b: &'p Expr) -> R<'p, Value<'p>> {
        // 左边已经定了结果，右边就不看了。
        if let BinOp::And | BinOp::Or = op {
            let left = self.bool(a)?;
            return Ok(Value::Bool(if left == (op == BinOp::Or) { left } else { self.bool(b)? }));
        }
        let (x, y) = (self.expr(a)?, self.expr(b)?);
        let (x, y) = match (x, y) {
            (Value::Int(x), Value::Int(y)) => (x, y),
            (Value::Str(s), Value::Str(t)) => {
                self.scan(s.len() + t.len())?;
                return equal(op, s.as_str() == t.as_str());
            }
            (Value::Bool(s), Value::Bool(t)) => return equal(op, s == t),
            _ => return broken("运算对不上类型"),
        };
        Ok(match op {
            BinOp::Eq => Value::Bool(x == y),
            BinOp::Ne => Value::Bool(x != y),
            BinOp::Lt => Value::Bool(x < y),
            BinOp::Le => Value::Bool(x <= y),
            BinOp::Gt => Value::Bool(x > y),
            BinOp::Ge => Value::Bool(x >= y),
            BinOp::BitOr => Value::Int(x | y),
            BinOp::BitAnd => Value::Int(x & y),
            BinOp::Add => Value::Int(checked(x.checked_add(y))?),
            BinOp::Sub => Value::Int(checked(x.checked_sub(y))?),
            BinOp::Mul => Value::Int(checked(x.checked_mul(y))?),
            // 除法向零取整，余数的符号跟着被除数；除以 0 也是 `None`。
            BinOp::Div => Value::Int(checked(x.checked_div(y))?),
            BinOp::Rem => Value::Int(checked(x.checked_rem(y))?),
            BinOp::And | BinOp::Or => return broken("运算对不上类型"),
        })
    }

    // ── 标准库 ────────────────────────────────────────────

    fn call(&mut self, f: Func, args: Vec<Value<'p>>) -> R<'p, Value<'p>> {
        if f.needs().is_some() {
            self.pay(SYSTEM)?;
        }
        if f.scans() {
            // 按参数里各段文字的长度加起来付；`Seq.nth` 按这串值背后那段文字的长度。
            let bytes = args.iter().map(|a| match a {
                Value::Str(t) => t.len(),
                Value::Seq(s) => s.bytes(),
                _ => 0,
            });
            self.scan(bytes.sum())?;
        }
        let mut args = args.into_iter();
        let (first, second) = (args.next(), args.next());
        Ok(match (f, first, second) {
            (Func::FsRead, Some(Value::Str(path)), Some(Value::Int(max))) => self.read(path.as_str(), max)?,
            (Func::FsReadDir, Some(Value::Str(path)), Some(Value::Int(max))) => self.read_dir(path.as_str(), max)?,
            (Func::FsExists, Some(Value::Str(path)), None) => {
                self.allowed(path.as_str(), true)?;
                Value::Bool(self.system.look().exists(path.as_str()).map_err(unavailable)?)
            }
            (Func::FsMode, Some(Value::Str(path)), None) => {
                self.allowed(path.as_str(), true)?;
                Value::Result(match self.system.look().mode(path.as_str()) {
                    Ok(mode) => Ok(Rc::new(Value::Int(i64::from(mode & 0o7777)))),
                    Err(e) => Err(Rc::new(Value::FsError(e))),
                })
            }
            (Func::FsTighten, Some(Value::Str(path)), None) => self.act(Need::Tighten, path.as_str())?,
            (Func::FsDemote, Some(Value::Str(path)), None) => self.act(Need::Demote, path.as_str())?,
            // 两份回执并成一份。同一处改动不会在两份里：几丁核对过每份只用一次，这里再看一眼。
            (Func::ChangeWith, Some(Value::Change(a)), Some(Value::Change(b))) if a & b == 0 => Value::Change(a | b),
            (Func::ChangeWith, ..) => return broken("同一份回执用了两次"),
            (Func::HostListeners, None, None) => Value::Seq(Seq::Listeners(self.listeners()?)),
            (Func::HostProcs, None, None) => Value::Seq(Seq::Procs(self.procs()?)),
            (Func::FindingPass, None, None) => Value::Finding(Finding::Pass),
            (Func::StrLines, Some(Value::Str(t)), None) => Value::Seq(Seq::Lines(t)),
            (Func::StrSplit, Some(Value::Str(t)), Some(Value::Str(sep))) => Value::Seq(Seq::Split(t, sep)),
            (Func::StrTrim, Some(Value::Str(t)), None) => Value::Str(t.trim()),
            (Func::StrStartsWith, Some(Value::Str(t)), Some(Value::Str(p))) => Value::Bool(t.as_str().starts_with(p.as_str())),
            (Func::StrEndsWith, Some(Value::Str(t)), Some(Value::Str(p))) => Value::Bool(t.as_str().ends_with(p.as_str())),
            (Func::StrContains, Some(Value::Str(t)), Some(Value::Str(p))) => Value::Bool(t.as_str().contains(p.as_str())),
            (Func::StrEqIgnoreCase, Some(Value::Str(t)), Some(Value::Str(p))) => Value::Bool(t.as_str().eq_ignore_ascii_case(p.as_str())),
            (Func::StrIsEmpty, Some(Value::Str(t)), None) => Value::Bool(t.len() == 0),
            (Func::StrStripPrefix, Some(Value::Str(t)), Some(Value::Str(p))) => Value::option(t.as_str().starts_with(p.as_str()).then(|| Value::Str(t.cut(p.len(), t.len())))),
            (Func::StrSplitOnce, Some(Value::Str(t)), Some(Value::Str(sep))) => Value::option(t.as_str().find(sep.as_str()).map(|i| Value::Tuple([Value::Str(t.cut(0, i)), Value::Str(t.cut(i + sep.len(), t.len()))].into()))),
            // 装不下的数、不是数字的，都是 `None`。
            (Func::StrParseInt, Some(Value::Str(t)), None) => Value::option(t.as_str().parse().ok().map(Value::Int)),
            (Func::SeqNth, Some(Value::Seq(seq)), Some(Value::Int(n))) => Value::option(match (usize::try_from(n), seq) {
                (Err(_), _) => None,
                // 表不用从头走。
                (Ok(i), Seq::Listeners(all)) => (i < all.len()).then_some(Value::Listener(all, i)),
                (Ok(i), Seq::Procs(all)) => (i < all.len()).then_some(Value::Proc(all, i)),
                (Ok(i), seq) => seq.walk().nth(i),
            }),
            (Func::SeqCollect, Some(Value::Seq(seq)), Some(Value::Int(max))) => {
                let max = usize::try_from(max).unwrap_or(0).min(MAX_ARRAY as usize);
                let mut items = Vec::new();
                let mut fits = true;
                for item in seq.walk() {
                    // 多出来了：不悄悄只收前面几个，整个算没收成。
                    if items.len() == max {
                        fits = false;
                        break;
                    }
                    self.pay(1)?;
                    items.push(item);
                }
                Value::option(fits.then(|| Value::Array(items.into())))
            }
            (Func::ArrayLen, Some(Value::Array(items)), None) => Value::Int(items.len() as i64),
            (Func::StrLen, Some(Value::Str(t)), None) => Value::Int(t.len() as i64),
            (Func::StrSubstr, Some(Value::Str(t)), Some(Value::Int(start))) => match args.next() {
                Some(Value::Int(len)) => Value::option(t.substr(start, len).map(Value::Str)),
                _ => return broken("参数对不上类型"),
            },
            (Func::ListenerLoopback, Some(Value::Listener(all, i)), None) => Value::Bool(all[i].loopback),
            _ => return broken("参数对不上类型"),
        })
    }

    /// 几丁核对过每次调用的路径都在契约里。要出门的时候再看一眼，只花几次比较。
    fn allowed(&self, path: &str, stat: bool) -> R<'p, ()> {
        let c = &self.program.contract;
        if c.reads.iter().any(|g| g.path == path) || (stat && c.stats.iter().any(|g| g.path == path)) {
            Ok(())
        } else {
            broken("路径不在契约里")
        }
    }

    /// 动手。几丁核对过：路径和动作在契约里，这个动作整个程序里只有一处、不在循环里。出门之前再看一眼。
    ///
    /// 真的改了，交给程序一份回执：这一次执行里的第几处改动。没改（本来就是好的）就没有回执。
    fn act(&mut self, need: Need, path: &str) -> R<'p, Value<'p>> {
        let Some(i) = self.program.contract.acts().position(|(n, g)| n == need && g.path == path) else { return broken("要改的路径不在契约里") };
        if std::mem::replace(&mut self.acted[i], true) {
            return broken("同一个动作做了两次");
        }
        // 回执一处一位。契约里最多 8 个路径，走不到这里。
        if self.journal.len() >= 31 {
            return broken("改动太多了");
        }
        let Sys::Act(hands) = &mut self.system else { return Err(Exit::Stop(Stop::Unavailable("这里只能看，不能改".into()))) };
        let done = match need {
            Need::Demote => hands.demote(path),
            _ => hands.tighten(path),
        };
        Ok(Value::Result(match done {
            Ok(Some(change)) => {
                // 先记下来再往下走：后面不管怎么停下，都照着它改回去。
                let receipt = 1u32 << self.journal.len();
                self.journal.push(change);
                Ok(Rc::new(Value::option(Some(Value::Change(receipt)))))
            }
            Ok(None) => Ok(Rc::new(Value::option(None))),
            Err(e) => Err(Rc::new(Value::FsError(e))),
        }))
    }

    /// 要读最多 `max` 字节、碰最多 `files` 个文件：额度够不够，先看好再去读。不会读完了才发现付不起。
    fn book(&mut self, path: &str, max: i64, files: u64) -> R<'p, u64> {
        self.allowed(path, false)?;
        let Ok(max) = u64::try_from(max) else { return broken("max 是负数") };
        self.booked = self.booked.saturating_add(max);
        if self.booked > self.max_bytes {
            return Err(Exit::Stop(Stop::OutOfBytes));
        }
        if max.div_ceil(GRAIN).saturating_add(files * SYSTEM) > self.max_steps - self.steps {
            return Err(Exit::Stop(Stop::OutOfSteps));
        }
        Ok(max)
    }

    fn read_dir(&mut self, path: &str, max: i64) -> R<'p, Value<'p>> {
        let max = self.book(path, max, MAX_FILES)?;
        let all = match self.system.look().read_dir(path, max, MAX_FILES as usize) {
            Ok(all) => all,
            Err(e) => return Ok(Value::Result(Err(Rc::new(Value::FsError(e))))),
        };
        let bytes = all.iter().filter_map(|(_, c)| c.as_ref().ok()).map(Vec::len).fold(0, usize::saturating_add);
        // 系统那一侧说好了不会超；真超了就当作太大，不往下走。
        let fail = if all.len() as u64 > MAX_FILES || bytes as u64 > max {
            Some(FsFail::TooBig)
        } else if all.iter().any(|(name, _)| name.len() as u64 > MAX_FILE_NAME) {
            Some(FsFail::Other)
        } else {
            None
        };
        if let Some(e) = fail {
            return Ok(Value::Result(Err(Rc::new(Value::FsError(e)))));
        }
        self.bytes += bytes as u64;
        self.pay(all.len() as u64 * SYSTEM)?;
        self.scan(bytes)?;
        let text = |raw| Value::Str(Text::read(repair(raw).into()));
        let files: Vec<Value<'p>> = all
            .into_iter()
            .map(|(name, content)| {
                let content = content.map(|c| Rc::new(text(c))).map_err(|e| Rc::new(Value::FsError(e)));
                Value::Tuple([text(name), Value::Result(content)].into())
            })
            .collect();
        Ok(Value::Result(Ok(Rc::new(Value::Seq(Seq::Files(files.into(), bytes))))))
    }

    fn read(&mut self, path: &str, max: i64) -> R<'p, Value<'p>> {
        let max = self.book(path, max, 0)?;
        Ok(Value::Result(match self.system.look().read(path, max) {
            Ok(raw) if raw.len() as u64 <= max => {
                self.bytes += raw.len() as u64;
                self.scan(raw.len())?;
                Ok(Rc::new(Value::Str(Text::read(repair(raw).into()))))
            }
            Ok(_) => Err(Rc::new(Value::FsError(FsFail::TooBig))),
            Err(e) => Err(Rc::new(Value::FsError(e))),
        }))
    }

    fn listeners(&mut self) -> R<'p, Rc<[Listener]>> {
        if let Some(all) = &self.listeners {
            return Ok(all.clone());
        }
        let mut all = self.system.look().listeners().map_err(unavailable)?;
        // 节点自己的诱捕端口不给程序看：不然每项检查都会把它们报成问题。
        all.retain(|l| !l.decoy);
        too_long("监听端口表", all.len(), MAX_LISTENERS)?;
        all.iter_mut().for_each(|l| l.process = short(std::mem::take(&mut l.process)));
        Ok(self.listeners.insert(all.into()).clone())
    }

    fn procs(&mut self) -> R<'p, Rc<[Proc]>> {
        if let Some(all) = &self.procs {
            return Ok(all.clone());
        }
        let mut all = self.system.look().procs().map_err(unavailable)?;
        too_long("进程表", all.len(), MAX_PROCS)?;
        if all.iter().any(|p| i64::from(p.pid) > MAX_PID) {
            return Err(Exit::Stop(Stop::Unavailable("节点给的进程表不对：进程号超出了范围".into())));
        }
        all.iter_mut().for_each(|p| p.name = short(std::mem::take(&mut p.name)));
        Ok(self.procs.insert(all.into()).clone())
    }
}

const FS_FAILS: [FsFail; 5] = [FsFail::NotFound, FsFail::Denied, FsFail::TooBig, FsFail::NotFile, FsFail::Other];

fn fs_variant(e: FsFail) -> Variant {
    match e {
        FsFail::NotFound => Variant::FsNotFound,
        FsFail::Denied => Variant::FsDenied,
        FsFail::TooBig => Variant::FsTooBig,
        FsFail::NotFile => Variant::FsNotFile,
        FsFail::Other => Variant::FsOther,
    }
}

fn unavailable<'p>(why: String) -> Exit<'p> {
    Exit::Stop(Stop::Unavailable(why))
}

fn too_long<'p>(what: &'static str, len: usize, max: u64) -> R<'p, ()> {
    if len as u64 > max {
        return Err(Exit::Stop(Stop::TableTooLong { what, len, max }));
    }
    Ok(())
}

fn checked<'p>(n: Option<i64>) -> R<'p, i64> {
    n.map_or_else(|| broken("算术出了范围"), Ok)
}

fn equal<'p>(op: BinOp, same: bool) -> R<'p, Value<'p>> {
    match op {
        BinOp::Eq => Ok(Value::Bool(same)),
        BinOp::Ne => Ok(Value::Bool(!same)),
        _ => broken("运算对不上类型"),
    }
}

/// 这里直接跑没有核对过的程序：几丁要是有错、放过了它们，解释器自己也得停下来，不能崩、不能越界。
#[cfg(test)]
mod tests {
    use super::*;
    use crate::Sandbox;

    fn go(text: &str) -> (Result<String, Stop>, u64) {
        let program = wye_types::check_source(text).unwrap();
        let mut system = Sandbox::parse("file /etc/shadow secret\nfile /etc/motd hello\nprocs").unwrap();
        system.files.insert("/etc/big".into(), (vec![b'\n'; 5000], 0));
        let ran = run(&program, &system);
        (ran.outcome.map(|f| format!("{f:?}")), ran.steps)
    }

    #[test]
    fn the_step_budget_stops_the_program() {
        let text = |steps: u64| format!("check t() -> Finding budget steps {steps} total {{ for _ in 0..9000000000000000000 {{ }} Finding::pass() }}");
        for steps in [1, 5, 100, 12_345] {
            assert_eq!(go(&text(steps)), (Err(Stop::OutOfSteps), steps));
        }
        // 正好够。
        assert_eq!(go("check t() -> Finding budget steps 1 total { Finding::pass() }"), (Ok("Pass".into()), 1));
    }

    #[test]
    fn the_read_budget_stops_the_program() {
        let text = |bytes: u64| format!("check t() -> Finding reads \"/etc/motd\" budget steps 10000, bytes {bytes} total {{ for _ in 0..2 {{ match fs::read(\"/etc/motd\", max: 100) {{ _ => {{}} }} }} Finding::pass() }}");
        assert_eq!(go(&text(199)).0, Err(Stop::OutOfBytes));
        assert_eq!(go(&text(200)).0, Ok("Pass".into()));
        // 剩下的步数读不满 `max:`，就不去读。
        let (outcome, steps) = go("check t() -> Finding reads \"/etc/big\" budget steps 100, bytes 5000 total { match fs::read(\"/etc/big\", max: 5000) { _ => Finding::pass() } }");
        assert_eq!(outcome, Err(Stop::OutOfSteps));
        assert!(steps < 100);
    }

    #[test]
    fn a_path_outside_the_contract_is_never_opened() {
        for call in ["fs::read(\"/etc/shadow\", max: 9)", "fs::mode(\"/etc/shadow\")", "fs::exists(\"/etc/shadow\")"] {
            for contract in ["", "reads \"/etc/motd\"", "stats \"/etc/shadow/\"", "stats \"/etc/shado\""] {
                let Ok(program) = wye_types::check_source(&format!("check t() -> Finding {contract} budget steps 10000, bytes 10000 total {{ match {call} {{ _ => Finding::pass() }} }}")) else { continue };
                assert_eq!(run(&program, &Sandbox::default()).outcome, Err(Stop::Broken("路径不在契约里")), "{contract} {call}");
            }
        }
        // 只声明了看属性，不能拿来读内容。
        assert_eq!(go("check t() -> Finding stats \"/etc/shadow\" budget steps 10000, bytes 10000 total { match fs::read(\"/etc/shadow\", max: 9) { _ => Finding::pass() } }").0, Err(Stop::Broken("路径不在契约里")));
    }

    /// 几丁核对过下标不会越界。没有经过几丁的程序，越界了也只是停下。
    #[test]
    fn an_index_outside_the_array_stops() {
        let text = |index: &str| format!("check t() -> Finding budget steps 1000, bytes 100 total {{ let a = [1, 2]; let n = 1; if a[{index}] > n {{ }} Finding::pass() }}");
        for index in ["2", "n + 1", "n - 2", "9223372036854775807"] {
            assert_eq!(go(&text(index)).0, Err(Stop::Broken("下标越界")), "{index}");
        }
        assert_eq!(go(&text("n")).0, Ok("Pass".into()));
        assert_eq!(go(&text("n - 1")).0, Ok("Pass".into()));
    }

    /// 缓冲区（S24）。步数照价目表手算：声明 3 步（语句、那个空数组、变量名）；`push` 一句 1 步加算那个值；
    /// 改一个成员一句 1 步加算下标、算值；取一个 1 步加算下标；问长度 2 步（调用、缓冲区的名字）。
    ///
    /// 几丁核对过加的时候还没满、取和改的下标都在已经放进去的那几个里。没有经过几丁的程序，对不上了也只是停下。
    #[test]
    fn a_buffer_grows_one_at_a_time_and_stays_inside_itself() {
        let go = |bytes: u64, body: &str, line: &str| {
            // 参数拿了必须用：没用到它的，前面垫一句空的判断。
            let used = if body.contains("line") { "" } else { "if line.is_empty() { } " };
            let text = format!("probe t(line: Str max 64) -> Int budget steps 1000, bytes {bytes} total {{ {used}let mut xs: [Int; max 2] = []; {body} }}");
            let program = wye_types::check_source(&text).unwrap_or_else(|d| panic!("{}：{body}", d.msg));
            let (made, steps) = call(&program, &[line], &Sandbox::default(), None);
            (made.map(|(v, _)| v), steps)
        };
        // 声明 3；push(line.len()) 3；push(7) 2；xs[1] = xs[0] 是语句 1、下标 1、取成员 2；最后：加 1、取成员 2、问长度 2。
        assert_eq!(go(16, "xs.push(line.len()); xs.push(7); xs[1] = xs[0]; xs[1] + xs.len()", "abc"), (Ok(Datum::Int(5)), 3 + 3 + 2 + 4 + 5));
        // 账是开跑之前整笔记下的：最多两个 Int，16 字节。
        assert_eq!(go(15, "xs.push(1); xs.len()", ""), (Err(Stop::OutOfBytes), 0));
        // 循环里声明的：每一圈都是一个新的、空的。
        assert_eq!(go(24, "let mut n = 0; for i in 0..3 { let mut ys: [Int; max 1] = []; ys.push(i); n += ys[0] + ys.len() + xs.len(); } n", "").0, Ok(Datum::Int(6)));
        // 满了还加。
        assert_eq!(go(16, "xs.push(1); xs.push(2); xs.push(3); xs.len()", "").0, Err(Stop::Broken("缓冲区满了")));
        // 要加的值是先算的：算它的时候出了事，说的是那件事。
        assert_eq!(go(16, "xs.push(1); xs.push(2); xs.push(1 / (xs.len() - 2)); xs.len()", "").0, Err(Stop::Broken("算术出了范围")));
        // 取还没放进去的：空的时候取第 0 个、正好等于个数的、负的、比最多几个还大的。
        for body in ["xs[0]", "xs.push(1); xs[1]", "xs.push(1); xs[0 - 1]", "xs.push(1); xs[2]", "xs.push(1); xs[9223372036854775807]"] {
            assert_eq!(go(16, body, "").0, Err(Stop::Broken("下标越界")), "{body}");
        }
        // 改还没放进去的。
        for body in ["xs[0] = 1; xs.len()", "xs.push(1); xs[1] = 2; xs.len()", "xs.push(1); xs[0 - 1] = 2; xs.len()", "xs.push(1); xs.push(2); xs[2] = 3; xs.len()"] {
            assert_eq!(go(16, body, "").0, Err(Stop::Broken("下标越界")), "{body}");
        }
    }

    /// 缓冲区实际占的地方：成员一个 `Value` 挨一个，地方是翻着倍要的，可从不超过它最多放的个数——
    /// 账是照“最多几个”记的，实际占的是“最多几个”乘一个成员实际多大，和数组是同一个倍数（见 `value.rs` 里那两条）。
    #[test]
    fn a_buffer_never_holds_room_for_more_than_its_max() {
        for max in [1usize, 2, 3, 4, 5, 7, 64, 100, 4096, 65_536] {
            let mut items: Vec<Value> = Vec::new();
            let mut asked = 0;
            while items.len() < max {
                if items.len() == items.capacity() {
                    let more = room(items.len(), max);
                    assert!(more >= 1 && items.len() + more <= max, "{max}");
                    items.reserve_exact(more);
                    asked += 1;
                }
                items.push(Value::Int(0));
                assert!(items.capacity() <= max, "最多 {max} 个，却要了 {} 个的地方", items.capacity());
            }
            // 翻着倍要：要的次数不跟着个数一起涨。
            assert!(asked <= 16, "{max}：要了 {asked} 次");
        }
    }

    /// 数组占的内存在开始之前就记上：变量 2 × 8 字节，写出来的那个式子 2 × 8 字节。
    #[test]
    fn arrays_are_booked_before_the_program_starts() {
        let text = |budget: &str| format!("check t() -> Finding budget steps 1000{budget} total {{ let a = [1, 2]; if a[0] > 0 {{ }} Finding::pass() }}");
        // let：语句 1、数组 1、两个数 2、模式 1；if：语句 1、if 1、比较 1、下标 1、两个数 2；最后 1。
        assert_eq!(go(&text(", bytes 32")), (Ok("Pass".into()), 12));
        assert_eq!(go(&text(", bytes 31")), (Err(Stop::OutOfBytes), 0));
        assert_eq!(go(&text("")), (Err(Stop::OutOfBytes), 0));
    }

    /// 几丁核对过：动的都在契约里、每个动作只有一处、不在循环里。没有经过几丁的修复，解释器自己再拦一遍，
    /// 拦住的时候已经做的改回去。
    #[test]
    fn a_fix_that_was_never_checked_still_cannot_do_more() {
        let fix_it = |text: &str, system: &str| {
            let program = wye_types::check_source(text).unwrap();
            let mut hands = Sandbox::parse(system).unwrap();
            let fixed = fix(&program, &mut hands);
            (fixed.outcome.map(|o| format!("{o:?}")), fixed.kept.len(), fixed.undone, hands)
        };
        let head = |contract: &str| format!("fix t() -> Outcome {contract} budget steps 10000 total");
        // 老老实实的一个动作：真的改了才有回执，拿着回执说“改了”。
        let one = |path: &str| format!("match fs::tighten(\"{path}\") {{ Ok(Some(c)) => Outcome::done(c, \"d\"), Ok(None) => Outcome::nothing(\"n\"), Err(_) => Outcome::failed(\"f\") }}");
        // 先动一个，回执拿在手里，后面再交代。
        let first = "let Ok(a) = fs::tighten(\"/etc/a\") else { return Outcome::failed(\"f\"); };";
        let last = "match a { Some(a) => Outcome::done(a, \"d\"), None => Outcome::nothing(\"n\") }";
        let both = "mode /etc/a 0666\nmode /etc/b 0666\n";
        // 动契约里没写的文件：不动。
        for contract in ["", "tightens \"/etc/a\"", "stats \"/etc/b\" tightens \"/etc/a\"", "tightens \"/etc/b/\"", "reads \"/etc/\" tightens \"/etc/a\"", "demotes \"/etc/b\""] {
            let Ok(_) = wye_types::check_source(&format!("{} {{ Outcome::nothing(\"n\") }}", head(contract))) else { continue };
            let (outcome, kept, undone, hands) = fix_it(&format!("{} {{ {} }}", head(contract), one("/etc/b")), both);
            assert_eq!((outcome, kept, undone), (Err(Stop::Broken("要改的路径不在契约里")), 0, 0), "{contract}");
            assert_eq!(hands.mode("/etc/b"), Ok(0o666), "{contract}");
        }
        // 契约里写的是另一种动作：也不动。
        let (outcome, kept, undone, hands) = fix_it(&format!("{} {{ {} }}", head("tightens \"/etc/s\""), one("/etc/s").replace("fs::tighten", "fs::demote")), "mode /etc/s 4777\n");
        assert_eq!((outcome, kept, undone, hands.mode("/etc/s")), (Err(Stop::Broken("要改的路径不在契约里")), 0, 0, Ok(0o4777)));
        // 同一个动作写了两处：第二次不做，第一次的改回去。
        let second = "match fs::tighten(\"/etc/a\") { Ok(Some(b)) => match a { Some(a) => Outcome::done(a.with(b), \"d\"), None => Outcome::done(b, \"d\") }, Ok(None) => match a { Some(a) => Outcome::done(a, \"d\"), None => Outcome::nothing(\"n\") }, Err(_) => match a { Some(a) => Outcome::reverted(a, \"r\"), None => Outcome::failed(\"f\") } }";
        let twice = format!("{} {{ {first} {second} }}", head("tightens \"/etc/a\""));
        let (outcome, kept, undone, hands) = fix_it(&twice, both);
        assert_eq!((outcome, kept, undone), (Err(Stop::Broken("同一个动作做了两次")), 0, 1));
        assert_eq!(hands.mode("/etc/a"), Ok(0o666));
        // 写在循环里：转到第二圈就停，前面做的改回去。文件本来就是好的也一样——算的是动作，不是改动。
        let round = "for _ in 0..3 { match fs::tighten(\"/etc/b\") { Ok(Some(b)) => return match a { Some(a) => Outcome::done(a.with(b), \"d\"), None => Outcome::done(b, \"d\") }, Ok(None) => {}, Err(_) => {} } }";
        let looped = format!("{} {{ {first} {round} {last} }}", head("tightens \"/etc/a\", \"/etc/b\""));
        for (system, undone) in [("mode /etc/a 0666\nmode /etc/b 0644\n", 1), ("mode /etc/a 0644\nmode /etc/b 0644\n", 0)] {
            let (outcome, kept, got, hands) = fix_it(&looped, system);
            assert_eq!((outcome, kept, got), (Err(Stop::Broken("同一个动作做了两次")), 0, undone), "{system}");
            assert_eq!(hands.files, Sandbox::parse(system).unwrap().files);
        }
        // 步数用完：也改回去。
        let slow = format!("fix t() -> Outcome tightens \"/etc/a\" budget steps 500 total {{ {first} for _ in 0..9000000000000000000 {{ }} {last} }}");
        let (outcome, kept, undone, hands) = fix_it(&slow, both);
        assert_eq!((outcome, kept, undone, hands.mode("/etc/a")), (Err(Stop::OutOfSteps), 0, 1, Ok(0o666)));
        // 老老实实的一次：留下。
        let honest = format!("{} {{ {} }}", head("tightens \"/etc/a\""), one("/etc/a"));
        let (outcome, kept, undone, hands) = fix_it(&honest, both);
        assert_eq!((outcome, kept, undone, hands.mode("/etc/a"), hands.mode("/etc/b")), (Ok("Done(\"d\")".into()), 1, 0, Ok(0o664), Ok(0o666)));
        // 执行检查的入口不执行修复，执行修复的入口不执行检查。
        let program = wye_types::check_source(&honest).unwrap();
        let system = Sandbox::parse(both).unwrap();
        let ran = run(&program, &system);
        assert!(matches!(ran.outcome, Err(Stop::Unavailable(_))) && ran.steps == 0);
        assert_eq!(system.mode("/etc/a"), Ok(0o666));
    }

    /// 几丁核对过每份回执恰好交代一次。它要是有错、放过了对不上的程序，解释器自己对一遍账：
    /// 结论里交代的回执不是这一次做了的全部改动，就当程序坏了，做了的改回去。
    #[test]
    fn a_fix_whose_receipts_do_not_add_up_keeps_nothing() {
        use wye_core::ir::Arm;
        let text = "fix t() -> Outcome tightens \"/etc/a\" budget steps 10000 total { match fs::tighten(\"/etc/a\") { Ok(Some(c)) => Outcome::done(c, \"d\"), Ok(None) => Outcome::nothing(\"n\"), Err(_) => Outcome::failed(\"f\") } }";
        // 类型检查器不放行这样的程序，所以从放行的那一个改出来：`change` 改的是“真的改了”的那一支。
        let broken = |change: &dyn Fn(&mut [Arm])| {
            let mut program = wye_types::check_source(text).unwrap();
            let Some(ExprKind::Match(_, arms)) = program.body.tail.as_mut().map(|e| &mut e.kind) else { panic!("不是 match") };
            change(arms);
            let mut hands = Sandbox::parse("mode /etc/a 0666\n").unwrap();
            let fixed = fix(&program, &mut hands);
            (fixed.outcome.map(|o| format!("{o:?}")), fixed.kept.len(), fixed.undone, hands.mode("/etc/a"))
        };
        // 没动过的：留下。
        assert_eq!(broken(&|_| {}), (Ok("Done(\"d\")".into()), 1, 0, Ok(0o664)));
        // 改了，却说“不用改”“没改成”：回执没有交代。
        for other in [1, 2] {
            let got = broken(&|arms| arms[0].body = arms[other].body.clone());
            assert_eq!(got, (Err(Stop::Broken("结论交代的回执和做了的改动对不上")), 0, 1, Ok(0o666)), "{other}");
        }
        // 同一份回执并了两次。
        let twice = |arms: &mut [Arm]| {
            let ExprKind::Call(_, args) = &mut arms[0].body.kind else { panic!("不是调用") };
            let receipt = args[0].clone();
            args[0] = Expr { ty: Ty::Change, kind: ExprKind::Call(Func::ChangeWith, vec![receipt.clone(), receipt]), at: args[0].at };
        };
        assert_eq!(broken(&twice), (Err(Stop::Broken("同一份回执用了两次")), 0, 1, Ok(0o666)));
        // 说“改了”，给的却不是回执。
        let empty = |arms: &mut [Arm]| {
            let ExprKind::Call(_, args) = &mut arms[0].body.kind else { panic!("不是调用") };
            args[0] = Expr { ty: Ty::Int, kind: ExprKind::Int(1), at: args[0].at };
        };
        assert_eq!(broken(&empty), (Err(Stop::Broken("结论没有拿到回执")), 0, 1, Ok(0o666)));
    }

    #[test]
    fn arithmetic_out_of_range_stops() {
        for e in ["9223372036854775807 + n", "-9223372036854775807 - 1 - n", "9223372036854775807 * (n + 1)", "n / (n - 1)", "n % (n - 1)", "(-9223372036854775807 - n) / (0 - n)", "-(-9223372036854775807 - n)"] {
            assert_eq!(go(&format!("check t() -> Finding budget steps 1000 total {{ let n = 1; if {e} == 0 {{ Finding::pass() }} else {{ Finding::pass() }} }}")).0, Err(Stop::Broken("算术出了范围")), "{e}");
        }
    }
}
