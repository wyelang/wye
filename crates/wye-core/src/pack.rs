//! 程序包：核心表示写成字节，下发给节点。
//!
//! 前端用 [`encode`] 写，几丁用 [`decode`] 读。读的这一半在可信基里，所以格式只求简单：
//! 从头到尾顺着读一遍，没有偏移表、没有回头引用、没有压缩。
//!
//! 三条规矩：
//!
//! - **一个程序只有一种编码**。数字只能写成最短的样子，结尾不能有多余的字节。读得出来的包，再写一遍得到的字节一定和原来一样
//!   （测试卡着）。所以“签名签的是这串字节”和“签的是这个程序”是一回事。
//! - **函数、变体、字段写名字，不写编号**。标准库以后增减、调换顺序，旧包里的意思不会悄悄变成另一个函数；不认识的名字直接拒。
//!   程序自己定义的类型是另一回事：它的变体、成员没有名字可写（名字是程序自己起的，不进包），写的是空名字加上第几个。
//! - **不带源文件里的位置，也不带变量的名字**。它们不影响程序做什么，几丁也不看；包里只有会被核对的东西。
//!
//! 版本有十个（0 到 4，6 到 10）：没有自己定义函数的程序是版本 0，和加函数之前一个字节都不差，所以旧节点照样认；
//! 有函数的是版本 1，变量表后面多一张函数表（不能是空的——空的就该写成版本 0）；
//! 有函数带着契约的是版本 2，函数表里每个函数多一段契约（至少有一个函数真的带着——都不带就该写成版本 1）；
//! 带着理由的、或者函数的契约里写了关系的是版本 3：函数表一定写（可以是空的），每个契约后面多两串关系，
//! 程序体后面多一张理由表（理由和关系至少要有一样——都没有就该写成前面三个版本里的一个）。
//! 用了数组的是版本 4；修复是版本 6：契约里多两张表（`tightens`、`demotes`），多一种类型（回执）。
//! 版本 5 是没有回执的那一版修复，不再写，也不再收：照它做的修复，“改了没有”和结论对不对得上没有人核对。
//! 关系里算上了可变变量的（`Program::moving`）是版本 7：版本 4 的样子，理由表后面多一张不变式表（可以是空的）；
//! 这样的修复是版本 8：版本 6 的样子，同样多一张不变式表。不这样算就过得了的程序，还是原来的版本，一个字节不差。
//! 版本 9（检查）和 10（修复）是带特性位的：版本号后面跟一个字节，位 0 是“关系里算上了可变变量”，位 1 是“按字节看文字”
//! （对 `Str` 变量取下标、`Str.len`、`Str.substr`）；表的样子同版本 7 / 8，不变式表只在位 0 是 1 的时候有。
//! 位 2 是“自己定义了类型”（S23）：特性位后面紧跟一张类型表（每个类型有几种情况、每种情况带哪几个成员；只能提到排在前面的类型），不能是空的。
//! 写成这两个版本的只有按字节看文字的、自己定义了类型的程序（位 1、位 2 至少有一个是 1）；不认识的位一律拒。以后加东西加位，不再加版本。
//! 不认识某个版本的旧节点把整包拒掉。
//!
//! 包可能是故意构造的：长度、套的层数都有上限，读到一半没了、多出来、不认识，一律是报错，不会崩。

use std::fmt;

use crate::ir::{Arm, At, BinOp, Block, Contract, Expr, ExprKind, FnContract, Function, Grant, Invariant, Iter, Limit, Local, Need, Pat, Program, Promise, Proof, Rel, Stmt, UnOp, What, VERSION, VERSION_WITHOUT_RECEIPTS, VERSION_WITH_ACTS, VERSION_WITH_ARRAYS, VERSION_WITH_CONTRACTS, VERSION_WITH_FLAGS, VERSION_WITH_FLAGS_ACTS, VERSION_WITH_FUNCS, VERSION_WITH_MOVING, VERSION_WITH_MOVING_ACTS, VERSION_WITH_PROOFS, FLAGS, FLAG_BYTES, FLAG_MOVING, FLAG_TYPES};
use crate::stdlib::{Field, Func, Variant};
use crate::ty::{Ty, TypeDef, VariantDef, MAX_TYPES, MAX_TY_DEPTH};
use std::sync::Arc;

/// 包的头四个字节。
pub const MAGIC: [u8; 4] = *b"WYE\0";

/// 一个包最多这么多字节。
///
/// 读出来的树比包大几十倍（一个字节的节点在内存里有上百字节），这个数也就管住了读包要用的内存。
pub const MAX_PACK: usize = 1 << 20;

/// 表达式、块、模式一层套一层，最多这么多层。
///
/// 源程序的嵌套上限是 64 层，变成核心表示后每层最多摊成三层。有测试卡着：前端放行的最深的程序装得下。
pub const MAX_NEST: u32 = 256;

/// 这串字节不是一个程序包。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Malformed {
    /// 读到第几个字节时发现的。
    pub at: usize,
    pub msg: String,
}

impl fmt::Display for Malformed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}（第 {} 个字节）", self.msg, self.at)
    }
}

type R<T> = Result<T, Malformed>;

// ── 写 ────────────────────────────────────────────────────

/// 把程序写成一个包。太大（超过 [`MAX_PACK`]）就是 `None`；探针也是 `None`：格式里没有地方写参数和返回类型，
/// 所以节点从包里读出来的只可能是检查。函数的契约里“对参数的要求”和参数不一样多的，也是 `None`：格式里不写个数。
pub fn encode(p: &Program) -> Option<Vec<u8>> {
    if p.is_probe() || !p.params.is_empty() || p.outs != 0 {
        return None;
    }
    if p.funcs.iter().any(|f| f.contract.as_ref().is_some_and(|c| c.needs.len() as u64 != u64::from(f.params))) {
        return None;
    }
    // 缓冲区只有探针能用：格式里没有地方写它。
    if p.uses_buffers() {
        return None;
    }
    // 公理是程序外面的代码，节点上没有：格式里没有地方写它。
    if p.funcs.iter().any(|f| f.outside.is_some()) {
        return None;
    }
    // 调用自己的函数只有探针能用：格式里没有地方写它。
    if p.uses_recursion() {
        return None;
    }
    // 类型参数写不进程序包：泛型函数在写程序的一侧就按用到的类型各出了一份，到这里不该还有。
    if p.ret.has_param() || p.locals.iter().any(|l| l.ty.has_param()) || p.funcs.iter().any(|f| f.ret.has_param()) {
        return None;
    }
    // 用了数组的（版本 4）格式和版本 3 一样，只是多认几样东西：数组的类型、造数组、取下标、说下标的理由。
    // 修复（版本 6）是版本 4 的样子，契约里多两张表。不是修复的程序，契约里不许有动作。
    let acts = p.is_fix();
    if !acts && p.contract.acts().next().is_some() {
        return None;
    }
    // 不变式表只有关系里算上可变变量的程序（版本 7、8）有地方写。
    if !p.moving && (!p.invariants.is_empty() || p.proofs.iter().any(|proof| matches!(proof.what, What::Kept(_)))) {
        return None;
    }
    let proofs = p.version() >= VERSION_WITH_PROOFS;
    let contracts = proofs || p.version() == VERSION_WITH_CONTRACTS;
    let mut w = Writer(MAGIC.to_vec());
    w.num(u64::from(p.version()));
    if p.version() >= VERSION_WITH_FLAGS {
        w.byte(p.flags());
    }
    // 类型表：第 i 个定义的编号就是 i，只提到排在前面的。对不上的写不出来（读的一方也读不进去）。
    if p.types.len() > MAX_TYPES || p.types.iter().enumerate().any(|(i, d)| d.id() as usize != i) {
        return None;
    }
    if p.uses_types() {
        w.list(&p.types, |w, d| w.list(d.variants(), |w, v| w.list(&v.fields, Writer::ty)));
    }
    w.text(&p.name);
    w.contract(&p.contract, acts);
    w.list(&p.locals, |w, l| {
        w.ty(&l.ty);
        w.flag(l.mutable);
    });
    if !p.funcs.is_empty() || proofs {
        w.list(&p.funcs, |w, f| {
            w.num(u64::from(f.locals));
            w.num(u64::from(f.params));
            w.ty(&f.ret);
            if contracts {
                w.fn_contract(f.contract.as_ref(), proofs);
            }
            w.block(&f.body);
        });
    }
    w.block(&p.body);
    if proofs {
        w.list(&p.proofs, Writer::proof);
    }
    if p.moving {
        w.list(&p.invariants, Writer::invariant);
    }
    (w.0.len() <= MAX_PACK).then_some(w.0)
}

struct Writer(Vec<u8>);

impl Writer {
    fn byte(&mut self, b: u8) {
        self.0.push(b);
    }

    fn flag(&mut self, on: bool) {
        self.byte(u8::from(on));
    }

    /// 每个字节放 7 位，低位在前；最高位说明后面还有没有。
    fn num(&mut self, mut n: u64) {
        while n >= 0x80 {
            self.byte(n as u8 | 0x80);
            n >>= 7;
        }
        self.byte(n as u8);
    }

    /// 有符号的数：0、-1、1、-2 … 依次写成 0、1、2、3 …
    fn int(&mut self, n: i64) {
        self.num(((n << 1) ^ (n >> 63)) as u64);
    }

    fn text(&mut self, s: &str) {
        self.num(s.len() as u64);
        self.0.extend_from_slice(s.as_bytes());
    }

    fn list<T>(&mut self, items: &[T], mut one: impl FnMut(&mut Writer, &T)) {
        self.num(items.len() as u64);
        items.iter().for_each(|i| one(self, i));
    }

    fn ty(&mut self, t: &Ty) {
        match t {
            Ty::Int => self.byte(0),
            Ty::Bool => self.byte(1),
            Ty::Str => self.byte(2),
            Ty::Unit => self.byte(3),
            Ty::Never => self.byte(4),
            Ty::Finding => self.byte(5),
            Ty::Outcome => self.byte(14),
            Ty::Change => self.byte(15),
            Ty::FsError => self.byte(6),
            Ty::Listener => self.byte(7),
            Ty::Proc => self.byte(8),
            // 程序包里写不出类型参数，也写不出字节（它只在缓冲区里，缓冲区只在探针里）：
            // 写成一个读的时候不认的标签，这个包谁都读不进去。
            Ty::Param(_) | Ty::Byte => self.byte(0xff),
            Ty::Option(t) => {
                self.byte(9);
                self.ty(t);
            }
            Ty::Result(t, e) => {
                self.byte(10);
                self.ty(t);
                self.ty(e);
            }
            Ty::Seq(t) => {
                self.byte(11);
                self.ty(t);
            }
            Ty::Tuple(items) => {
                self.byte(12);
                self.list(items, Writer::ty);
            }
            Ty::Array(t, max) => {
                self.byte(13);
                self.ty(t);
                self.num(u64::from(*max));
            }
            // 自己定义的类型：类型表里的第几个。
            Ty::Def(d) => {
                self.byte(16);
                self.num(u64::from(d.id()));
            }
        }
    }

    /// 变体：语言自带的写名字；自己定义的写一个空名字，后面跟着是第几种情况。
    fn variant(&mut self, v: Variant) {
        match v {
            Variant::Of(k) => {
                self.num(0);
                self.num(u64::from(k));
            }
            v => self.text(v.name()),
        }
    }

    fn contract(&mut self, c: &Contract, acts: bool) {
        self.list(&c.reads, |w, g| w.text(&g.path));
        self.list(&c.stats, |w, g| w.text(&g.path));
        if acts {
            self.list(&c.tightens, |w, g| w.text(&g.path));
            self.list(&c.demotes, |w, g| w.text(&g.path));
        }
        self.flag(c.ports.is_some());
        self.flag(c.procs.is_some());
        for limit in [&c.steps, &c.bytes] {
            self.flag(limit.is_some());
            if let Some(l) = limit {
                self.num(l.value);
            }
        }
        self.flag(c.total);
    }

    /// 函数的契约：有没有；每个参数的要求（和参数一样多，不另写个数）；有没有对结果的保证。
    /// 版本 3 里后面再跟两串关系：参数之间的，结果和参数之间的。
    fn fn_contract(&mut self, c: Option<&FnContract>, relations: bool) {
        self.flag(c.is_some());
        let Some(c) = c else { return };
        for need in &c.needs {
            match need {
                Need::Any => self.byte(0),
                Need::Within(lo, hi) => {
                    self.byte(1);
                    self.int(*lo);
                    self.int(*hi);
                }
                Need::Max(max) => {
                    self.byte(2);
                    self.num(*max);
                }
                // 收缓冲区的函数写不进程序包（带缓冲区的程序走不到这里）：用一个没有人收的标签。
                Need::Buffer => self.byte(0xff),
            }
        }
        self.flag(c.ensures.is_some());
        if let Some(p) = &c.ensures {
            self.int(p.lo);
            self.int(p.hi);
        }
        if relations {
            self.list(&c.relations, |w, r| w.rel(r, false));
            self.list(&c.promises, |w, r| w.rel(r, true));
        }
    }

    /// 一条关系：各项（第几个参数，系数）；结果的系数（只有 `ensures` 里的写）；常数。
    fn rel(&mut self, r: &Rel, result: bool) {
        self.list(&r.terms, |w, (param, coef)| {
            w.num(u64::from(*param));
            w.int(*coef);
        });
        if result {
            self.int(r.result);
        }
        self.int(r.constant);
    }

    /// 一条理由：说的是哪个表达式、是什么；`mu`；各项（第几条已知的关系，乘数）。
    fn proof(&mut self, p: &Proof) {
        self.num(u64::from(p.node));
        match p.what {
            What::Upper => self.byte(0),
            What::Lower => self.byte(1),
            What::Span => self.byte(2),
            What::Requires(k) => {
                self.byte(3);
                self.num(u64::from(k));
            }
            What::Ensures(k) => {
                self.byte(4);
                self.num(u64::from(k));
            }
            What::Index => self.byte(5),
            // 说缓冲区的理由写不进程序包（带缓冲区的程序走不到这里）：用一个没有人收的标签。
            What::Room | What::Place => self.byte(0xff),
            What::Kept(k) => {
                self.byte(6);
                self.num(u64::from(k));
            }
        }
        self.num(p.mu);
        self.cited(&p.terms);
    }

    /// 用到的各条关系：（第几条，乘数）。
    fn cited(&mut self, terms: &[(u32, u64)]) {
        self.list(terms, |w, (fact, by)| {
            w.num(u64::from(*fact));
            w.num(*by);
        });
    }

    /// 一条不变式：挂在哪个循环上；各项（变量，系数）；常数；进循环时成立的理由（`mu`，用到的各条关系）。
    fn invariant(&mut self, inv: &Invariant) {
        self.num(u64::from(inv.node));
        self.list(&inv.terms, |w, (id, coef)| {
            w.num(u64::from(*id));
            w.int(*coef);
        });
        self.int(inv.constant);
        self.num(inv.mu);
        self.cited(&inv.by);
    }

    fn block(&mut self, b: &Block) {
        self.ty(&b.ty);
        self.list(&b.stmts, Writer::stmt);
        self.flag(b.tail.is_some());
        if let Some(e) = &b.tail {
            self.expr(e);
        }
    }

    fn stmt(&mut self, s: &Stmt) {
        match s {
            Stmt::Let { pat, init, else_ } => {
                self.byte(if else_.is_some() { 1 } else { 0 });
                self.pat(pat);
                self.expr(init);
                if let Some(b) = else_ {
                    self.block(b);
                }
            }
            Stmt::For { pat, iter, body, .. } => {
                self.byte(if matches!(iter, Iter::Range(..)) { 2 } else { 3 });
                self.pat(pat);
                match iter {
                    Iter::Range(lo, hi) => {
                        self.expr(lo);
                        self.expr(hi);
                    }
                    Iter::Each(e) => self.expr(e),
                }
                self.block(body);
            }
            Stmt::Assign { local, value } => {
                self.byte(4);
                self.num(u64::from(*local));
                self.expr(value);
            }
            Stmt::Expr(e) => {
                self.byte(5);
                self.expr(e);
            }
            // 缓冲区的两种语句写不进程序包（带缓冲区的程序走不到这里）：用一个没有人收的标签。
            Stmt::Push { .. } | Stmt::Put { .. } => self.byte(0xff),
        }
    }

    fn expr(&mut self, e: &Expr) {
        self.ty(&e.ty);
        match &e.kind {
            ExprKind::Int(n) => {
                self.byte(0);
                self.int(*n);
            }
            ExprKind::Str(s) => {
                self.byte(1);
                self.text(s);
            }
            ExprKind::Bool(b) => {
                self.byte(2);
                self.flag(*b);
            }
            ExprKind::Local(id) => {
                self.byte(3);
                self.num(u64::from(*id));
            }
            ExprKind::Call(f, args) => {
                self.byte(4);
                self.text(f.name());
                self.list(args, Writer::expr);
            }
            // 借缓冲区也一样：带缓冲区的程序走不到这里。
            ExprKind::Lend(_) => self.byte(0xff),
            ExprKind::Invoke(k, args) => {
                self.byte(17);
                self.num(u64::from(*k));
                self.list(args, Writer::expr);
            }
            ExprKind::Make(v, args) => {
                self.byte(5);
                self.variant(*v);
                self.list(args, Writer::expr);
            }
            ExprKind::Field(inner, f) => {
                self.byte(6);
                // 字段也一样：自己定义的成员写空名字加第几个。
                match f {
                    Field::Part(i) => {
                        self.num(0);
                        self.num(u64::from(*i));
                    }
                    f => self.text(f.name()),
                }
                self.expr(inner);
            }
            ExprKind::Unary(op, inner) => {
                self.byte(7);
                self.byte(match op {
                    UnOp::Not => 0,
                    UnOp::Neg => 1,
                });
                self.expr(inner);
            }
            ExprKind::Binary(op, a, b) => {
                self.byte(8);
                self.text(op.symbol());
                self.expr(a);
                self.expr(b);
            }
            ExprKind::Tuple(items) => {
                self.byte(9);
                self.list(items, Writer::expr);
            }
            ExprKind::Block(b) => {
                self.byte(10);
                self.block(b);
            }
            ExprKind::If(cond, then, other) => {
                self.byte(if other.is_some() { 12 } else { 11 });
                self.expr(cond);
                self.block(then);
                if let Some(e) = other {
                    self.expr(e);
                }
            }
            ExprKind::Match(subject, arms) => {
                self.byte(13);
                self.expr(subject);
                self.list(arms, |w, arm| {
                    w.pat(&arm.pat);
                    w.flag(arm.guard.is_some());
                    if let Some(g) = &arm.guard {
                        w.expr(g);
                    }
                    w.expr(&arm.body);
                });
            }
            ExprKind::Return(inner) => {
                self.byte(14);
                self.expr(inner);
            }
            ExprKind::Break => self.byte(15),
            ExprKind::Continue => self.byte(16),
            ExprKind::Array(items) => {
                self.byte(18);
                self.list(items, Writer::expr);
            }
            ExprKind::Index(id, index) => {
                self.byte(19);
                self.num(u64::from(*id));
                self.expr(index);
            }
        }
    }

    fn pat(&mut self, p: &Pat) {
        match p {
            Pat::Wild => self.byte(0),
            Pat::Bind(id) => {
                self.byte(1);
                self.num(u64::from(*id));
            }
            Pat::Int(n) => {
                self.byte(2);
                self.int(*n);
            }
            Pat::Str(s) => {
                self.byte(3);
                self.text(s);
            }
            Pat::Bool(b) => {
                self.byte(4);
                self.flag(*b);
            }
            Pat::Variant(v, subs) => {
                self.byte(5);
                self.variant(*v);
                self.list(subs, Writer::pat);
            }
            Pat::Tuple(subs) => {
                self.byte(6);
                self.list(subs, Writer::pat);
            }
            Pat::Or(subs) => {
                self.byte(7);
                self.list(subs, Writer::pat);
            }
        }
    }
}

// ── 读 ────────────────────────────────────────────────────

/// 把一个包读成程序。读得出来只说明格式对，不说明程序守规矩——那是几丁的事。
pub fn decode(bytes: &[u8]) -> R<Program> {
    let mut r = Reader { bytes, at: 0, depth: 0, funcs: false, contracts: false, relations: false, arrays: false, array_seen: false, acts: false, moving: false, by_byte: false, types: Vec::new(), shapes: false };
    if bytes.len() > MAX_PACK {
        return r.bad(format!("程序包有 {} 字节，最多 {MAX_PACK}", bytes.len()));
    }
    if !bytes.starts_with(&MAGIC) {
        return r.bad("这不是 Wye 的程序包");
    }
    r.at = MAGIC.len();
    let version = r.num()?;
    if version > u64::from(VERSION_WITH_FLAGS_ACTS) {
        return r.bad(format!("程序包是版本 {version} 的，这里只认版本 {VERSION} 到 {VERSION_WITH_ARRAYS} 和版本 {VERSION_WITH_ACTS} 到 {VERSION_WITH_FLAGS_ACTS}"));
    }
    if version == u64::from(VERSION_WITHOUT_RECEIPTS) {
        return r.bad(format!("版本 {VERSION_WITHOUT_RECEIPTS} 的程序包是没有回执的修复，已经不收了：用现在的前端重新打包（版本 {VERSION_WITH_ACTS}）"));
    }
    r.funcs = version >= u64::from(VERSION_WITH_FUNCS);
    r.contracts = version >= u64::from(VERSION_WITH_CONTRACTS);
    r.relations = version >= u64::from(VERSION_WITH_PROOFS);
    r.arrays = version >= u64::from(VERSION_WITH_ARRAYS);
    r.acts = [VERSION_WITH_ACTS, VERSION_WITH_MOVING_ACTS, VERSION_WITH_FLAGS_ACTS].into_iter().any(|v| version == u64::from(v));
    r.moving = version == u64::from(VERSION_WITH_MOVING) || version == u64::from(VERSION_WITH_MOVING_ACTS);
    let flagged = version >= u64::from(VERSION_WITH_FLAGS);
    if flagged {
        let flags = r.byte()?;
        if flags & !FLAGS != 0 {
            return r.bad(format!("版本 {version} 的程序包里有这里不认识的特性位（{flags:#04x}）"));
        }
        if flags & (FLAG_BYTES | FLAG_TYPES) == 0 {
            return r.bad(format!("版本 {version} 的程序包是按字节看文字的、或者自己定义了类型的程序：都没有用到的要写成前面的版本"));
        }
        r.moving = flags & FLAG_MOVING != 0;
        r.by_byte = flags & FLAG_BYTES != 0;
        r.shapes = flags & FLAG_TYPES != 0;
    }
    if r.shapes {
        r.type_table()?;
    }
    let moving = r.moving;
    let name = r.text()?.to_string();
    let contract = r.contract()?;
    if r.acts && contract.acts().next().is_none() {
        return r.bad(format!("版本 {version} 的程序包是修复，契约里至少要有一个动作：什么都不改的要写成检查"));
    }
    let locals = r.list(|r| Ok(Local { name: String::new(), ty: r.ty(1)?, mutable: r.flag()? }))?;
    let funcs = if r.funcs { r.list(Reader::function)? } else { Vec::new() };
    if r.funcs && !r.relations && funcs.is_empty() {
        return r.bad(format!("版本 {version} 的程序包里至少要有一个函数：没有函数的程序要写成版本 {VERSION}"));
    }
    if r.contracts && !r.relations && funcs.iter().all(|f| f.contract.is_none()) {
        return r.bad(format!("版本 {VERSION_WITH_CONTRACTS} 的程序包里至少要有一个带契约的函数：都不带的要写成版本 {VERSION_WITH_FUNCS}"));
    }
    let body = r.block()?;
    let proofs = if r.relations { r.list(Reader::proof)? } else { Vec::new() };
    if r.relations && !r.arrays && proofs.is_empty() && !funcs.iter().any(|f| f.contract.as_ref().is_some_and(FnContract::relational)) {
        return r.bad(format!("版本 {VERSION_WITH_PROOFS} 的程序包里至少要有一条理由，或者有函数的契约里写了关系：都没有的要写成前面的版本"));
    }
    if version == u64::from(VERSION_WITH_ARRAYS) && !r.array_seen {
        return r.bad(format!("版本 {VERSION_WITH_ARRAYS} 的程序包里至少要有一处用到数组：没有用到的要写成前面的版本"));
    }
    let invariants = if moving { r.list(Reader::invariant)? } else { Vec::new() };
    if r.at != bytes.len() {
        return r.bad("程序已经结束，后面还有多余的字节");
    }
    let ret = if r.acts { Ty::Outcome } else { Ty::Finding };
    let types = std::mem::take(&mut r.types);
    let program = Program { name, at: At::default(), params: Vec::new(), outs: 0, ret, contract, types, locals, funcs, body, proofs, moving, invariants };
    // 对文字的变量取下标，读的时候看不出来（要看变量表）：读完了对一遍。一个程序只有一种编码。
    if program.uses_bytes() != r.by_byte {
        return r.bad(match (r.by_byte, flagged) {
            (true, _) => format!("版本 {version} 的程序包里写了按字节看文字那一位，就至少要有一处按字节看文字：没有用到的不能写这一位"),
            (false, true) => format!("版本 {version} 的程序包里没有写按字节看文字那一位，里面不能对文字取下标"),
            (false, false) => format!("版本 {VERSION_WITH_FLAGS} 以前的程序包里不能按字节看文字（对文字取下标）"),
        });
    }
    Ok(program)
}

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
    depth: u32,
    /// 这个包是带函数的版本：只有它里面可以有对函数的调用。
    funcs: bool,
    /// 这个包是函数带契约的版本：每个函数多一段契约。
    contracts: bool,
    /// 这个包是带理由的版本（3 和以后的）：契约后面多两串关系，程序体后面多一张理由表。
    relations: bool,
    /// 这个包是用了数组的版本：只有它里面可以有数组的类型、造数组、取下标、收成数组、问长度。
    arrays: bool,
    /// 关系里算上可变变量的程序（版本 7、8）：理由里可以说“不变式过了这一句赋值还成立”。
    moving: bool,
    /// 读到过数组的类型没有。
    array_seen: bool,
    /// 这个包是修复（版本 6、8、10）：只有它的契约里有动作，只有它里面可以动手、可以给出修复的结论、可以有回执。
    acts: bool,
    /// 这个包是按字节看文字的（版本 9、10，特性位 1）：只有它里面可以有 `Str.len`、`Str.substr`、对文字取下标。
    by_byte: bool,
    /// 这个包自己定义了类型（版本 9、10，特性位 2）：只有它里面可以有类型表、自己定义的类型和它们的变体、成员。
    shapes: bool,
    /// 读到现在的类型表。一个定义只能提到已经在这里面的。
    types: Vec<Arc<TypeDef>>,
}

impl<'a> Reader<'a> {
    fn bad<T>(&self, msg: impl Into<String>) -> R<T> {
        Err(Malformed { at: self.at, msg: msg.into() })
    }

    fn byte(&mut self) -> R<u8> {
        let Some(b) = self.bytes.get(self.at) else { return self.bad("程序包不完整") };
        self.at += 1;
        Ok(*b)
    }

    fn flag(&mut self) -> R<bool> {
        match self.byte()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => self.bad("这里只能是 0 或 1"),
        }
    }

    fn num(&mut self) -> R<u64> {
        let mut out = 0u64;
        for shift in (0..64).step_by(7) {
            let b = self.byte()?;
            let part = u64::from(b & 0x7f);
            // 第十个字节只剩一位可用。
            if shift == 63 && part > 1 {
                return self.bad("数字太大");
            }
            out |= part << shift;
            if b < 0x80 {
                // 最后一个字节是 0（而且不止一个字节）：同一个数的另一种写法，不收。
                if b == 0 && shift > 0 {
                    return self.bad("数字没有写成最短的样子");
                }
                return Ok(out);
            }
        }
        self.bad("数字太长")
    }

    fn int(&mut self) -> R<i64> {
        let n = self.num()?;
        Ok((n >> 1) as i64 ^ -((n & 1) as i64))
    }

    fn id(&mut self) -> R<u32> {
        match u32::try_from(self.num()?) {
            Ok(id) => Ok(id),
            Err(_) => self.bad("编号太大"),
        }
    }

    fn text(&mut self) -> R<&'a str> {
        let len = self.num()?;
        let end = usize::try_from(len).ok().and_then(|n| self.at.checked_add(n));
        let Some(raw) = end.and_then(|end| self.bytes.get(self.at..end)) else { return self.bad("程序包不完整：文字没有写完") };
        let Ok(s) = std::str::from_utf8(raw) else { return self.bad("文字不是 UTF-8") };
        self.at += raw.len();
        Ok(s)
    }

    /// 一串东西。每一项至少占一个字节，所以项数写得再大，读到包的结尾也就停了；不按声称的项数预留内存。
    fn list<T>(&mut self, mut one: impl FnMut(&mut Self) -> R<T>) -> R<Vec<T>> {
        let n = self.num()?;
        let mut out = Vec::new();
        for _ in 0..n {
            out.push(one(self)?);
        }
        Ok(out)
    }

    /// 往里走一层。
    fn deeper<T>(&mut self, inner: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        if self.depth >= MAX_NEST {
            return self.bad(format!("套得太深：最多 {MAX_NEST} 层"));
        }
        self.depth += 1;
        let out = inner(self)?;
        self.depth -= 1;
        Ok(out)
    }

    fn ty(&mut self, depth: usize) -> R<Ty> {
        if depth > MAX_TY_DEPTH {
            return self.bad(format!("类型套得太深：最多 {MAX_TY_DEPTH} 层"));
        }
        Ok(match self.byte()? {
            0 => Ty::Int,
            1 => Ty::Bool,
            2 => Ty::Str,
            3 => Ty::Unit,
            4 => Ty::Never,
            5 => Ty::Finding,
            14 if self.acts => Ty::Outcome,
            15 if self.acts => Ty::Change,
            6 => Ty::FsError,
            7 => Ty::Listener,
            8 => Ty::Proc,
            9 => Ty::option(self.ty(depth + 1)?),
            10 => Ty::result(self.ty(depth + 1)?, self.ty(depth + 1)?),
            11 => Ty::seq(self.ty(depth + 1)?),
            12 => Ty::Tuple(self.list(|r| r.ty(depth + 1))?),
            13 if self.arrays => {
                self.array_seen = true;
                Ty::array(self.ty(depth + 1)?, self.id()?)
            }
            16 if self.shapes => {
                let id = self.id()?;
                match self.types.get(id as usize) {
                    Some(def) => Ty::Def(def.clone()),
                    None => return self.bad(format!("类型表里（还）没有第 {id} 个类型：只能提到排在前面的")),
                }
            }
            _ => return self.bad("不认识的类型"),
        })
    }

    /// 类型表：一个挨一个地读，读好一个才放进表里，所以后面的只能提到前面的。
    fn type_table(&mut self) -> R<()> {
        let n = self.num()?;
        if n == 0 {
            return self.bad("程序包里写着自己定义了类型，类型表却是空的：没有定义类型的不能写这一位");
        }
        if n > MAX_TYPES as u64 {
            return self.bad(format!("程序包里定义了 {n} 种类型，最多 {MAX_TYPES} 种"));
        }
        for id in 0..n as u32 {
            let variants = self.list(|r| Ok(VariantDef { name: String::new(), fields: r.list(|r| r.ty(2))?, names: Vec::new() }))?;
            match TypeDef::new(id, "", false, variants) {
                Ok(def) => self.types.push(Arc::new(def)),
                Err(why) => return self.bad(format!("类型表里的第 {id} 个类型不成样子（{why:?}）")),
            }
        }
        Ok(())
    }

    /// 变体：空名字后面跟着的是自己定义的类型的第几种情况（只有带类型表的包里能有）。
    fn variant(&mut self) -> R<Variant> {
        if self.shapes && self.bytes.get(self.at) == Some(&0) {
            self.at += 1;
            return Ok(Variant::Of(self.id()?));
        }
        self.named("变体", Variant::ALL, Variant::name)
    }

    fn contract(&mut self) -> R<Contract> {
        let at = At::default();
        let grant = |r: &mut Self| Ok(Grant { path: r.text()?.to_string(), at });
        let reads = self.list(grant)?;
        let stats = self.list(grant)?;
        let (tightens, demotes) = if self.acts { (self.list(grant)?, self.list(grant)?) } else { (Vec::new(), Vec::new()) };
        let ports = self.flag()?.then_some(at);
        let procs = self.flag()?.then_some(at);
        let mut limit = || Ok(if self.flag()? { Some(Limit { value: self.num()?, at }) } else { None });
        let (steps, bytes) = (limit()?, limit()?);
        Ok(Contract { reads, stats, tightens, demotes, ports, procs, steps, bytes, total: self.flag()? })
    }

    fn function(&mut self) -> R<Function> {
        let (locals, params, ret) = (self.id()?, self.id()?, self.ty(1)?);
        let contract = if self.contracts { self.fn_contract(params)? } else { None };
        Ok(Function { name: String::new(), at: At::default(), locals, params, ret, contract, outside: None, recur: None, body: self.block()? })
    }

    /// 每个参数一项。参数个数写得再大，读到包的结尾也就停了；不按声称的个数预留内存。
    fn fn_contract(&mut self, params: u32) -> R<Option<FnContract>> {
        if !self.flag()? {
            return Ok(None);
        }
        let mut needs = Vec::new();
        for _ in 0..params {
            needs.push(match self.byte()? {
                0 => Need::Any,
                1 => Need::Within(self.int()?, self.int()?),
                2 => Need::Max(self.num()?),
                _ => return self.bad("不认识的参数要求"),
            });
        }
        let ensures = if self.flag()? { Some(Promise { lo: self.int()?, hi: self.int()?, at: At::default() }) } else { None };
        let (relations, promises) = if self.relations { (self.list(|r| r.rel(false))?, self.list(|r| r.rel(true))?) } else { (Vec::new(), Vec::new()) };
        Ok(Some(FnContract { needs, ensures, relations, promises }))
    }

    fn rel(&mut self, result: bool) -> R<Rel> {
        let terms = self.list(|r| Ok((r.id()?, r.int()?)))?;
        let result = if result { self.int()? } else { 0 };
        Ok(Rel { terms, result, constant: self.int()?, at: At::default() })
    }

    fn proof(&mut self) -> R<Proof> {
        let node = self.id()?;
        let what = match self.byte()? {
            0 => What::Upper,
            1 => What::Lower,
            2 => What::Span,
            3 => What::Requires(self.id()?),
            4 => What::Ensures(self.id()?),
            5 if self.arrays => What::Index,
            6 if self.moving => What::Kept(self.id()?),
            _ => return self.bad("不认识的理由"),
        };
        Ok(Proof { node, what, mu: self.num()?, terms: self.list(|r| Ok((r.id()?, r.num()?)))? })
    }

    fn invariant(&mut self) -> R<Invariant> {
        let node = self.id()?;
        let terms = self.list(|r| Ok((r.id()?, r.int()?)))?;
        Ok(Invariant { node, terms, constant: self.int()?, mu: self.num()?, by: self.list(|r| Ok((r.id()?, r.num()?)))? })
    }

    fn block(&mut self) -> R<Block> {
        self.deeper(|r| {
            let ty = r.ty(1)?;
            let stmts = r.list(Self::stmt)?;
            let tail = if r.flag()? { Some(r.boxed()?) } else { None };
            Ok(Block { stmts, tail, ty })
        })
    }

    fn stmt(&mut self) -> R<Stmt> {
        let at = At::default();
        Ok(match self.byte()? {
            0 => Stmt::Let { pat: self.pat()?, init: self.expr()?, else_: None },
            1 => Stmt::Let { pat: self.pat()?, init: self.expr()?, else_: Some(self.block()?) },
            2 => Stmt::For { pat: self.pat()?, iter: Iter::Range(self.expr()?, self.expr()?), body: self.block()?, at },
            3 => Stmt::For { pat: self.pat()?, iter: Iter::Each(self.expr()?), body: self.block()?, at },
            4 => Stmt::Assign { local: self.id()?, value: self.expr()? },
            5 => Stmt::Expr(self.expr()?),
            _ => return self.bad("不认识的语句"),
        })
    }

    fn boxed(&mut self) -> R<Box<Expr>> {
        Ok(Box::new(self.expr()?))
    }

    fn expr(&mut self) -> R<Expr> {
        self.deeper(|r| {
            let ty = r.ty(1)?;
            let kind = r.kind()?;
            Ok(Expr { ty, kind, at: At::default() })
        })
    }

    fn kind(&mut self) -> R<ExprKind> {
        Ok(match self.byte()? {
            0 => ExprKind::Int(self.int()?),
            1 => ExprKind::Str(self.text()?.to_string()),
            2 => ExprKind::Bool(self.flag()?),
            3 => ExprKind::Local(self.id()?),
            4 => {
                let f = self.func()?;
                ExprKind::Call(f, self.list(Self::expr)?)
            }
            5 => {
                let v = self.variant()?;
                ExprKind::Make(v, self.list(Self::expr)?)
            }
            6 => {
                let f = self.field()?;
                ExprKind::Field(self.boxed()?, f)
            }
            7 => {
                let op = match self.byte()? {
                    0 => UnOp::Not,
                    1 => UnOp::Neg,
                    _ => return self.bad("不认识的运算符"),
                };
                ExprKind::Unary(op, self.boxed()?)
            }
            8 => {
                let op = self.named("运算符", BinOp::ALL, BinOp::symbol)?;
                ExprKind::Binary(op, self.boxed()?, self.boxed()?)
            }
            9 => ExprKind::Tuple(self.list(Self::expr)?),
            10 => ExprKind::Block(self.block()?),
            11 => ExprKind::If(self.boxed()?, self.block()?, None),
            12 => ExprKind::If(self.boxed()?, self.block()?, Some(self.boxed()?)),
            13 => ExprKind::Match(self.boxed()?, self.list(|r| Ok(Arm { pat: r.pat()?, guard: if r.flag()? { Some(r.expr()?) } else { None }, body: r.expr()? }))?),
            14 => ExprKind::Return(self.boxed()?),
            15 => ExprKind::Break,
            16 => ExprKind::Continue,
            17 if self.funcs => ExprKind::Invoke(self.id()?, self.list(Self::expr)?),
            18 if self.arrays => ExprKind::Array(self.list(Self::expr)?),
            19 if self.arrays => ExprKind::Index(self.id()?, self.boxed()?),
            _ => return self.bad("不认识的表达式"),
        })
    }

    // 下面这几个单独写成函数：`kind` 是一层套一层往里走的，它自己用的栈越少越好。

    /// 标准库里的一个函数，和“这个版本的包里能不能用它”。
    fn func(&mut self) -> R<Func> {
        let f = self.named("函数", Func::ALL, Func::name)?;
        if matches!(f, Func::SeqCollect | Func::ArrayLen) && !self.arrays {
            return self.bad(format!("版本 {VERSION_WITH_ARRAYS} 以前的程序包里不能用 {}", f.name()));
        }
        if f.bytes() && !self.by_byte {
            return self.bad(match self.shapes {
                true => format!("没有写按字节看文字那一位的程序包里不能用 {}", f.name()),
                false => format!("版本 {VERSION_WITH_FLAGS} 以前的程序包里不能用 {}", f.name()),
            });
        }
        if f.fix_only() && !self.acts {
            return self.bad(format!("只有修复（版本 {VERSION_WITH_ACTS} 的程序包）里能用 {}", f.name()));
        }
        Ok(f)
    }

    /// 字段：空名字后面跟着的是自己定义的类型的第几个成员（只有带类型表的包里能有）。
    fn field(&mut self) -> R<Field> {
        if self.shapes && self.bytes.get(self.at) == Some(&0) {
            self.at += 1;
            return Ok(Field::Part(self.id()?));
        }
        self.named("字段", Field::ALL, Field::name)
    }

    /// 表里的一个名字。
    fn named<T: Copy, const N: usize>(&mut self, what: &str, all: [T; N], name: fn(T) -> &'static str) -> R<T> {
        let got = self.text()?;
        match all.into_iter().find(|x| name(*x) == got) {
            Some(x) => Ok(x),
            // 名字来自包里，可能是任何东西：印出来之前去掉特殊字符，也不印太长。
            None => self.bad(format!("标准库里没有这个{what}：{}", got.chars().take(40).flat_map(char::escape_debug).collect::<String>())),
        }
    }

    fn pat(&mut self) -> R<Pat> {
        self.deeper(|r| {
            Ok(match r.byte()? {
                0 => Pat::Wild,
                1 => Pat::Bind(r.id()?),
                2 => Pat::Int(r.int()?),
                3 => Pat::Str(r.text()?.to_string()),
                4 => Pat::Bool(r.flag()?),
                5 => {
                    let v = r.variant()?;
                    Pat::Variant(v, r.list(Self::pat)?)
                }
                6 => Pat::Tuple(r.list(Self::pat)?),
                7 => Pat::Or(r.list(Self::pat)?),
                _ => return r.bad("不认识的模式"),
            })
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn numbers(f: impl Fn(&mut Writer)) -> Vec<u8> {
        let mut w = Writer(Vec::new());
        f(&mut w);
        w.0
    }

    fn reader(bytes: &[u8]) -> Reader<'_> {
        Reader { bytes, at: 0, depth: 0, funcs: false, contracts: false, relations: false, arrays: false, array_seen: false, acts: false, moving: false, by_byte: false, types: Vec::new(), shapes: false }
    }

    #[test]
    fn numbers_have_exactly_one_spelling() {
        for n in [0, 1, 127, 128, 300, 16_383, 16_384, u64::from(u32::MAX), u64::MAX - 1, u64::MAX] {
            assert_eq!(reader(&numbers(|w| w.num(n))).num(), Ok(n));
        }
        for n in [0, -1, 1, -64, 63, 64, i64::MIN, i64::MIN + 1, i64::MAX] {
            assert_eq!(reader(&numbers(|w| w.int(n))).int(), Ok(n));
        }
        assert_eq!(numbers(|w| w.num(300)), [0xac, 0x02]);
        // 多写一个 0 字节还是同一个数：不收。
        assert!(reader(&[0x80, 0x00]).num().unwrap_err().msg.contains("最短"));
        assert!(reader(&[0xac, 0x82, 0x00]).num().unwrap_err().msg.contains("最短"));
        // 超过 64 位的。
        assert!(reader(&[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x02]).num().unwrap_err().msg.contains("太大"));
        assert!(reader(&[0xff; 12]).num().is_err());
        assert!(reader(&[0x80]).num().unwrap_err().msg.contains("不完整"));
    }

    fn tiny() -> Program {
        let pass = Expr { ty: Ty::Finding, kind: ExprKind::Call(Func::FindingPass, Vec::new()), at: At::default() };
        Program { name: "t".into(), at: At::default(), params: Vec::new(), outs: 0, ret: Ty::Finding, contract: Contract { steps: Some(Limit { value: 1, at: At::default() }), total: true, ..Contract::default() }, types: Vec::new(), locals: Vec::new(), funcs: Vec::new(), body: Block { stmts: Vec::new(), tail: Some(Box::new(pass)), ty: Ty::Finding }, proofs: Vec::new(), moving: false, invariants: Vec::new() }
    }

    /// 最小的一个包，逐个字节写出来：格式变了，这里会先知道。
    #[test]
    fn the_smallest_package_byte_by_byte() {
        let mut want = b"WYE\0".to_vec();
        want.push(0); // 版本
        want.extend([1, b't']); // 名字
        want.extend([0, 0, 0, 0]); // reads、stats、ports、procs
        want.extend([1, 1, 0, 1]); // steps 1；没有 bytes；total
        want.push(0); // 没有变量
        want.extend([5, 0, 1]); // 块：Finding，没有语句，有结尾的值
        want.extend([5, 4, 13]); // 表达式：Finding，调用，名字 13 个字节
        want.extend(b"Finding::pass");
        want.push(0); // 没有参数
        assert_eq!(encode(&tiny()).unwrap(), want);
        assert_eq!(decode(&want), Ok(tiny()));
        // 少一个字节、多一个字节都不行。
        for cut in 0..want.len() {
            assert!(decode(&want[..cut]).is_err(), "{cut}");
        }
        want.push(0);
        assert!(decode(&want).unwrap_err().msg.contains("多余"));
        want.pop();
        want[4] = 11;
        assert!(decode(&want).unwrap_err().msg.contains("版本 11"));
    }

    /// 带一个函数的最小的包：`fn one() -> Int { 1 }`，程序体里调用它一次。
    fn with_func() -> Program {
        let at = At::default();
        let int = |kind| Expr { ty: Ty::Int, kind, at };
        let mut p = tiny();
        p.funcs.push(Function { name: String::new(), at, locals: 0, params: 0, ret: Ty::Int, contract: None, outside: None, recur: None, body: Block { stmts: Vec::new(), tail: Some(Box::new(int(ExprKind::Int(1)))), ty: Ty::Int } });
        let cond = Expr { ty: Ty::Bool, kind: ExprKind::Binary(BinOp::Eq, Box::new(int(ExprKind::Invoke(0, Vec::new()))), Box::new(int(ExprKind::Int(1)))), at };
        p.body.stmts.push(Stmt::Expr(Expr { ty: Ty::Unit, kind: ExprKind::If(Box::new(cond), Block { stmts: Vec::new(), tail: None, ty: Ty::Unit }, None), at }));
        p
    }

    #[test]
    fn functions_make_it_version_one() {
        let p = with_func();
        let bytes = encode(&p).unwrap();
        let mut want = b"WYE\0".to_vec();
        want.push(1); // 版本
        want.extend([1, b't', 0, 0, 0, 0, 1, 1, 0, 1]); // 名字和契约，同上
        want.push(0); // 没有变量
        want.push(1); // 一个函数
        want.extend([0, 0, 0]); // 0 个变量，0 个参数，交出 Int
        want.extend([0, 0, 1, 0, 0, 2]); // 块：Int，没有语句，结尾是数字 1
        want.extend([5, 1]); // 程序体：Finding，一句话
        want.extend([5, 3, 11]); // 这句话是一个表达式：Unit，没有 else 的 if
        want.extend([1, 8, 2, b'=', b'=']); // 条件：Bool，==
        want.extend([0, 17, 0, 0]); // 左边：Int，调用第 0 个函数，没有参数
        want.extend([0, 0, 2]); // 右边：数字 1
        want.extend([3, 0, 0]); // if 的块：Unit，空的
        want.extend([1, 5, 4, 13]);
        want.extend(b"Finding::pass");
        want.push(0);
        assert_eq!(bytes, want);
        assert_eq!(decode(&bytes), Ok(p));
        for cut in 0..bytes.len() {
            assert!(decode(&bytes[..cut]).is_err(), "{cut}");
        }
        // 同一串字节标成版本 0：没有函数表，多出来的读不通。
        let mut old = bytes.clone();
        old[4] = 0;
        assert!(decode(&old).is_err());
        // 版本 0 里不许有对函数的调用。
        let mut p = with_func();
        p.funcs.clear();
        assert!(decode(&encode(&p).unwrap()).unwrap_err().msg.contains("不认识的表达式"));
        // 版本 1 而函数表是空的：同一个程序的另一种写法，不收。
        let mut empty = encode(&tiny()).unwrap();
        empty[4] = 1;
        empty.insert(15, 0);
        assert!(decode(&empty).unwrap_err().msg.contains("至少要有一个函数"), "{:?}", decode(&empty));
    }

    /// 带契约的最小的包：`fn same(n: Int) -> Int requires n >= 0 && n <= 9 ensures result <= 9 { n }`，程序体里调用它一次。
    fn with_contract() -> Program {
        let at = At::default();
        let int = |kind| Expr { ty: Ty::Int, kind, at };
        let mut p = with_func();
        p.locals.push(Local { name: String::new(), ty: Ty::Int, mutable: false });
        let f = &mut p.funcs[0];
        (f.locals, f.params) = (1, 1);
        f.contract = Some(FnContract { needs: vec![Need::Within(0, 9)], ensures: Some(Promise { lo: i64::MIN, hi: 9, at }), relations: Vec::new(), promises: Vec::new() });
        f.body.tail = Some(Box::new(int(ExprKind::Local(0))));
        let Stmt::Expr(Expr { kind: ExprKind::If(cond, ..), .. }) = &mut p.body.stmts[0] else { unreachable!() };
        let ExprKind::Binary(_, call, _) = &mut cond.kind else { unreachable!() };
        call.kind = ExprKind::Invoke(0, vec![int(ExprKind::Int(1))]);
        p
    }

    #[test]
    fn contracts_make_it_version_two() {
        let p = with_contract();
        let bytes = encode(&p).unwrap();
        let mut want = b"WYE\0".to_vec();
        want.push(2); // 版本
        want.extend([1, b't', 0, 0, 0, 0, 1, 1, 0, 1]); // 名字和契约，同上
        want.extend([1, 0, 0]); // 一个变量：Int，不可变
        want.push(1); // 一个函数
        want.extend([1, 1, 0]); // 1 个变量，1 个参数，交出 Int
        want.push(1); // 带契约
        want.extend([1, 0, 18]); // 参数：在 0 到 9 之间
        want.extend([1, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01, 18]); // 保证：结果在最小的数到 9 之间
        want.extend([0, 0, 1, 0, 3, 0]); // 块：Int，没有语句，结尾是变量 $0
        want.extend([5, 1]);
        want.extend([5, 3, 11]);
        want.extend([1, 8, 2, b'=', b'=']);
        want.extend([0, 17, 0, 1, 0, 0, 2]); // 左边：Int，调用第 0 个函数，一个参数：数字 1
        want.extend([0, 0, 2]);
        want.extend([3, 0, 0]);
        want.extend([1, 5, 4, 13]);
        want.extend(b"Finding::pass");
        want.push(0);
        assert_eq!(bytes, want);
        assert_eq!(decode(&bytes), Ok(p));
        for cut in 0..bytes.len() {
            assert!(decode(&bytes[..cut]).is_err(), "{cut}");
        }
        // 同一串字节标成版本 1：函数表里没有契约那一段，读不通。
        let mut old = bytes.clone();
        old[4] = 1;
        assert!(decode(&old).is_err());
        // 没有契约的函数在版本 2 里写一个 0；整个包里一个带契约的都没有：同一个程序的另一种写法，不收。
        let mut none = encode(&with_func()).unwrap();
        none[4] = 2;
        none.insert(20, 0);
        assert!(decode(&none).unwrap_err().msg.contains("至少要有一个带契约的函数"), "{:?}", decode(&none));
        // 两个函数、只有一个带契约：另一个照样写那个 0。
        let mut two = with_contract();
        two.funcs.push(Function { name: String::new(), at: At::default(), locals: 0, params: 0, ret: Ty::Int, contract: None, outside: None, recur: None, body: two.funcs[0].body.clone() });
        assert_eq!(decode(&encode(&two).unwrap()), Ok(two));
        // 不认识的要求。
        let mut odd = bytes.clone();
        odd[23] = 3;
        assert!(decode(&odd).unwrap_err().msg.contains("不认识的参数要求"));
        // 要求和参数不一样多：写不成包。
        let mut p = with_contract();
        p.funcs[0].contract.as_mut().unwrap().needs.push(Need::Any);
        assert_eq!(encode(&p), None);
        // 不带契约的程序，版本没有变。
        assert_eq!((tiny().version(), with_func().version(), with_contract().version()), (0, 1, 2));
    }

    /// 带理由的最小的包：没有函数，程序体的那个表达式上挂一条空的理由。
    #[test]
    fn proofs_make_it_version_three() {
        let mut p = tiny();
        p.proofs.push(Proof { node: 0, what: What::Upper, mu: 1, terms: Vec::new() });
        let bytes = encode(&p).unwrap();
        let mut want = b"WYE\0".to_vec();
        want.push(3); // 版本
        want.extend([1, b't', 0, 0, 0, 0, 1, 1, 0, 1]); // 名字和契约，同上
        want.push(0); // 没有变量
        want.push(0); // 函数表：空的也要写
        want.extend([5, 0, 1, 5, 4, 13]);
        want.extend(b"Finding::pass");
        want.push(0);
        want.push(1); // 一条理由
        want.extend([0, 0, 1, 0]); // 第 0 个表达式，上界，mu 是 1，没有用到哪条关系
        assert_eq!(bytes, want);
        assert_eq!(decode(&bytes), Ok(p));
        for cut in 0..bytes.len() {
            assert!(decode(&bytes[..cut]).is_err(), "{cut}");
        }
        // 理由表是空的、契约里也没有关系：同一个程序的另一种写法，不收。
        let mut none = bytes[..bytes.len() - 4].to_vec();
        *none.last_mut().unwrap() = 0;
        assert!(decode(&none).unwrap_err().msg.contains("至少要有一条理由"), "{:?}", decode(&none));
        // 标成版本 0：多出来的读不通。
        let mut old = bytes.clone();
        old[4] = 0;
        assert!(decode(&old).is_err());
        // 不认识的理由。
        let mut odd = bytes.clone();
        let at = odd.len() - 3;
        odd[at] = 5;
        assert!(decode(&odd).unwrap_err().msg.contains("不认识的理由"));

        // 每一种理由、带乘数的、契约里写了关系的：写出去读回来是同一个程序。
        let mut p = with_contract();
        p.locals.push(Local { name: String::new(), ty: Ty::Int, mutable: false });
        let f = &mut p.funcs[0];
        (f.locals, f.params) = (2, 2);
        let c = f.contract.as_mut().unwrap();
        c.needs.push(Need::Any);
        c.relations.push(Rel { terms: vec![(0, 1), (1, -1)], result: 0, constant: 1, at: At::default() });
        c.promises.push(Rel { terms: vec![(1, -2)], result: 1, constant: i64::MIN, at: At::default() });
        assert_eq!(p.version(), 3);
        assert_eq!(decode(&encode(&p).unwrap()), Ok(p.clone()));
        for (k, what) in [What::Upper, What::Lower, What::Span, What::Requires(0), What::Ensures(300)].into_iter().enumerate() {
            p.proofs.push(Proof { node: k as u32, what, mu: 1 + k as u64, terms: vec![(0, 1), (7, u64::MAX)] });
        }
        let bytes = encode(&p).unwrap();
        assert_eq!(decode(&bytes), Ok(p.clone()));
        for cut in 0..bytes.len() {
            assert!(decode(&bytes[..cut]).is_err(), "{cut}");
        }
        // 去掉关系和理由，还是原来的版本 2，一个字节不差。
        let c = p.funcs[0].contract.as_mut().unwrap();
        c.relations.clear();
        c.promises.clear();
        p.proofs.clear();
        assert_eq!(p.version(), 2);
    }

    /// 用了数组的最小的包：`let a = [7, 8]; if a[1] == 8 { }`。
    fn with_array() -> Program {
        let at = At::default();
        let int = |kind| Expr { ty: Ty::Int, kind, at };
        let mut p = tiny();
        p.locals.push(Local { name: String::new(), ty: Ty::array(Ty::Int, 2), mutable: false });
        let made = Expr { ty: Ty::array(Ty::Int, 2), kind: ExprKind::Array(vec![int(ExprKind::Int(7)), int(ExprKind::Int(8))]), at };
        p.body.stmts.push(Stmt::Let { pat: Pat::Bind(0), init: made, else_: None });
        let taken = int(ExprKind::Index(0, Box::new(int(ExprKind::Int(1)))));
        let cond = Expr { ty: Ty::Bool, kind: ExprKind::Binary(BinOp::Eq, Box::new(taken), Box::new(int(ExprKind::Int(8)))), at };
        p.body.stmts.push(Stmt::Expr(Expr { ty: Ty::Unit, kind: ExprKind::If(Box::new(cond), Block { stmts: Vec::new(), tail: None, ty: Ty::Unit }, None), at }));
        p
    }

    /// 最小的一项修复：动一次手，结果接在一个变量里，说“不用改”。
    /// （格式读得进来；回执没有交代，几丁不会放行——那不是这里的事。）
    fn tiny_fix() -> Program {
        let at = At::default();
        let text = |s: &str| Expr { ty: Ty::Str, kind: ExprKind::Str(s.into()), at };
        let handed = Ty::result(Ty::option(Ty::Change), Ty::FsError);
        let act = Expr { ty: handed.clone(), kind: ExprKind::Call(Func::FsTighten, vec![text("/a")]), at };
        let say = Expr { ty: Ty::Outcome, kind: ExprKind::Call(Func::OutcomeNothing, vec![text("n")]), at };
        let contract = Contract { tightens: vec![Grant { path: "/a".into(), at }], steps: Some(Limit { value: 1, at }), total: true, ..Contract::default() };
        let body = Block { stmts: vec![Stmt::Let { pat: Pat::Bind(0), init: act, else_: None }], tail: Some(Box::new(say)), ty: Ty::Outcome };
        Program { name: "t".into(), at, params: Vec::new(), outs: 0, ret: Ty::Outcome, contract, types: Vec::new(), locals: vec![Local { name: String::new(), ty: handed, mutable: false }], funcs: Vec::new(), body, proofs: Vec::new(), moving: false, invariants: Vec::new() }
    }

    #[test]
    fn a_fix_is_version_six() {
        let p = tiny_fix();
        assert!(p.is_fix() && !p.is_probe());
        let bytes = encode(&p).unwrap();
        let mut head = b"WYE\0".to_vec();
        head.push(6); // 版本
        head.extend([1, b't']); // 名字
        head.extend([0, 0]); // reads、stats
        head.extend([1, 2, b'/', b'a', 0]); // tightens、demotes：只有这个版本有这两张表
        head.extend([0, 0]); // ports、procs
        head.extend([1, 1, 0, 1]); // steps 1；没有 bytes；total
        head.extend([1, 10, 9, 15, 6, 0]); // 一个变量：Result<Option<回执>, FsError>，不可变
        head.push(0); // 函数表：空的也要写
        head.extend([14, 1]); // 程序体：Outcome，一句话
        assert!(bytes.starts_with(&head), "{bytes:?}");
        assert!(bytes.ends_with(&[0])); // 理由表：可以是空的
        assert_eq!(decode(&bytes), Ok(p.clone()));
        for cut in 0..bytes.len() {
            assert!(decode(&bytes[..cut]).is_err(), "{cut}");
        }
        // 标成前面的版本：读不成——契约里没有那两张表，也不认识修复的结论和回执。
        for version in 0..6 {
            let mut old = bytes.clone();
            old[4] = version;
            assert!(decode(&old).is_err(), "{version}");
        }
        // 版本 5 是没有回执的那一版修复：不管里面是什么，一概不收。
        let mut old = bytes.clone();
        old[4] = 5;
        assert!(decode(&old).unwrap_err().msg.contains("已经不收了"));
        let mut newer = bytes.clone();
        newer[4] = 11;
        assert!(decode(&newer).unwrap_err().msg.contains("只认版本 0 到 4 和版本 6 到 10"));
        // 标成版本 7（检查）：契约里没有那两张表，读不成。
        newer[4] = 7;
        assert!(decode(&newer).is_err());
        // 第二种动作写在第二张表里。
        let mut q = p.clone();
        q.contract.demotes = vec![Grant { path: "/b".into(), at: At::default() }];
        let both = encode(&q).unwrap();
        assert_eq!(&both[9..17], [1, 2, b'/', b'a', 1, 2, b'/', b'b']);
        assert_eq!(decode(&both), Ok(q));
        // 前面的版本里不许动手，也不许给修复的结论：名字认得，也不收。
        let mut q = tiny();
        q.body.stmts = p.body.stmts.clone();
        q.proofs.push(Proof { node: 0, what: What::Upper, mu: 1, terms: Vec::new() });
        q.locals = p.locals.clone();
        assert!(decode(&encode(&q).unwrap()).unwrap_err().msg.contains("不认识的类型"), "回执这种类型，前面的版本不认识");
        // 类型写成别的（格式上读得进来），函数的名字也不收。
        q.locals[0].ty = Ty::Int;
        if let Stmt::Let { init, .. } = &mut q.body.stmts[0] {
            init.ty = Ty::Int;
        }
        assert!(decode(&encode(&q).unwrap()).unwrap_err().msg.contains("只有修复（版本 6 的程序包）里能用 fs::tighten"));
        let mut q = tiny();
        q.body.tail = p.body.tail.clone();
        // 修复的结论连类型都不认识，读到类型那一个字节就停了。
        assert!(decode(&encode(&q).unwrap()).is_err());
        // 契约里有动作的，只能是修复：检查带着它打不成包。
        let mut q = tiny();
        q.contract.tightens = p.contract.tightens.clone();
        assert_eq!(encode(&q), None);
        let mut q = tiny();
        q.contract.demotes = p.contract.tightens.clone();
        assert_eq!(encode(&q), None);
        // 修复的契约里一个动作都没有：不收。
        let mut q = p.clone();
        q.contract.tightens.clear();
        assert!(decode(&encode(&q).unwrap()).unwrap_err().msg.contains("至少要有一个动作"));
        // 检查标成版本 6：不是同一个程序的另一种写法，读不成。
        let mut up = encode(&tiny()).unwrap();
        up[4] = 6;
        assert!(decode(&up).is_err());
        // 读回来的修复，给出的是修复的结论。
        assert_eq!(decode(&bytes).unwrap().ret, Ty::Outcome);
        assert_eq!(decode(&encode(&tiny()).unwrap()).unwrap().ret, Ty::Finding);
    }

    /// 关系里算上可变变量的：版本 7，理由表后面多一张不变式表；修复是版本 8。
    #[test]
    fn counting_mutable_variables_makes_it_version_seven() {
        let mut p = tiny();
        p.moving = true;
        assert_eq!(p.version(), 7);
        let bytes = encode(&p).unwrap();
        let mut want = b"WYE\0".to_vec();
        want.push(7); // 版本
        want.extend([1, b't', 0, 0, 0, 0, 1, 1, 0, 1]); // 名字和契约，同上
        want.push(0); // 没有变量
        want.push(0); // 函数表：空的也要写
        want.extend([5, 0, 1, 5, 4, 13]);
        want.extend(b"Finding::pass");
        want.push(0);
        want.push(0); // 理由表
        want.push(0); // 不变式表：空的也要写
        assert_eq!(bytes, want);
        assert_eq!(decode(&bytes), Ok(p.clone()));
        // 带上不变式：挂在第 0 个表达式上，$0 − $1 + 3 ≤ 0，mu 是 2，用到第 1 条关系（乘 5）和不变式表里的第 0 条（乘 1）。
        p.locals = vec![Local { name: String::new(), ty: Ty::Int, mutable: true }, Local { name: String::new(), ty: Ty::Int, mutable: false }];
        p.invariants.push(Invariant { node: 0, terms: vec![(0, 1), (1, -1)], constant: 3, mu: 2, by: vec![(1, 5), (crate::rules::HELD, 1)] });
        p.proofs.push(Proof { node: 0, what: What::Upper, mu: 1, terms: vec![(crate::rules::HELD, 1)] });
        let bytes = encode(&p).unwrap();
        // 最后是不变式表：一条；第 0 个表达式；两项；常数 3；mu 2；两条关系。
        assert!(bytes.ends_with(&[1, 0, 2, 0, 2, 1, 1, 6, 2, 2, 1, 5, 0x80, 0x80, 0x80, 0x80, 0x08, 1]), "{bytes:?}");
        assert_eq!(decode(&bytes), Ok(p.clone()));
        for cut in 0..bytes.len() {
            assert!(decode(&bytes[..cut]).is_err(), "{cut}");
        }
        // 标成前面的版本：不变式表是多出来的字节。
        for version in 0..7 {
            let mut old = bytes.clone();
            old[4] = version;
            assert!(decode(&old).is_err(), "{version}");
        }
        // 不算可变变量的程序带着不变式：格式里没有地方写。
        let mut q = p.clone();
        q.moving = false;
        assert_eq!(encode(&q), None);
        // “第 0 条不变式过了这一句赋值还成立”的理由，也只有这样的程序能带：写成 6、第几条。
        let mut kept = p.clone();
        kept.proofs.push(Proof { node: 0, what: What::Kept(0), mu: 1, terms: Vec::new() });
        let with = encode(&kept).unwrap();
        assert_eq!(decode(&with), Ok(kept.clone()));
        for version in 0..7 {
            let mut old = with.clone();
            old[4] = version;
            assert!(decode(&old).is_err(), "{version}");
        }
        (kept.moving, kept.invariants) = (false, Vec::new());
        assert_eq!(encode(&kept), None);
        // 这样的修复是版本 8：版本 6 的样子，最后多一张不变式表。
        let mut fix = tiny_fix();
        let plain = encode(&fix).unwrap();
        fix.moving = true;
        assert_eq!(fix.version(), 8);
        let bytes = encode(&fix).unwrap();
        assert_eq!((bytes[4], &bytes[5..bytes.len() - 1], bytes[bytes.len() - 1]), (8, &plain[5..], 0));
        assert_eq!(decode(&bytes), Ok(fix.clone()));
        assert_eq!(decode(&bytes).unwrap().ret, Ty::Outcome);
        // 检查标成版本 8、修复标成版本 7：都读不成。
        let mut odd = bytes.clone();
        odd[4] = 7;
        assert!(decode(&odd).is_err());
        let mut odd = encode(&p).unwrap();
        odd[4] = 8;
        assert!(decode(&odd).is_err());
    }

    /// 按字节看文字的最小的包：`let s = "ab"; if 这一处 == 98 { }`，“这一处”是 `s[1]` 或者 `s.len()`。
    fn with_bytes(len: bool) -> Program {
        let at = At::default();
        let int = |kind| Expr { ty: Ty::Int, kind, at };
        let mut p = tiny();
        p.locals.push(Local { name: String::new(), ty: Ty::Str, mutable: false });
        p.body.stmts.push(Stmt::Let { pat: Pat::Bind(0), init: Expr { ty: Ty::Str, kind: ExprKind::Str("ab".into()), at }, else_: None });
        let taken = match len {
            true => int(ExprKind::Call(Func::StrLen, vec![Expr { ty: Ty::Str, kind: ExprKind::Local(0), at }])),
            false => int(ExprKind::Index(0, Box::new(int(ExprKind::Int(1))))),
        };
        let cond = Expr { ty: Ty::Bool, kind: ExprKind::Binary(BinOp::Eq, Box::new(taken), Box::new(int(ExprKind::Int(98)))), at };
        p.body.stmts.push(Stmt::Expr(Expr { ty: Ty::Unit, kind: ExprKind::If(Box::new(cond), Block { stmts: Vec::new(), tail: None, ty: Ty::Unit }, None), at }));
        p
    }

    /// 按字节看文字的程序：版本 9，版本号后面多一个字节，一位一种特性；修复是版本 10。
    #[test]
    fn looking_at_bytes_makes_it_version_nine() {
        let p = with_bytes(false);
        assert_eq!((p.version(), p.flags(), p.uses_bytes()), (9, FLAG_BYTES, true));
        let bytes = encode(&p).unwrap();
        let mut want = b"WYE\0".to_vec();
        want.push(9); // 版本
        want.push(2); // 特性位：只有“按字节看文字”那一位
        want.extend([1, b't', 0, 0, 0, 0, 1, 1, 0, 1]); // 名字和契约，同上
        want.extend([1, 2, 0]); // 一个变量：Str；不可变
        want.push(0); // 函数表：空的也要写
        want.extend([5, 2]); // 程序体：Finding，两句话
        want.extend([0, 1, 0]); // let，没有 else；模式是第 0 个变量
        want.extend([2, 1, 2, b'a', b'b']); // 值：Str，写出来的文字，两个字节
        want.extend([5, 3, 11]); // 一个表达式：Unit，没有 else 的 if
        want.extend([1, 8, 2, b'=', b'=']); // 条件：Bool，==
        want.extend([0, 19, 0]); // 左边：Int，取第 0 个变量的下标——和数组的下标是同一种写法，分得开靠的是变量的类型
        want.extend([0, 0, 2]); // 下标：数字 1
        want.extend([0, 0, 0xc4, 1]); // 右边：数字 98
        want.extend([3, 0, 0]); // if 的块：Unit，空的
        want.extend([1, 5, 4, 13]);
        want.extend(b"Finding::pass");
        want.push(0);
        want.push(0); // 理由表：可以是空的
        assert_eq!(bytes, want);
        assert_eq!(decode(&bytes), Ok(p.clone()));
        for cut in 0..bytes.len() {
            assert!(decode(&bytes[..cut]).is_err(), "{cut}");
        }
        // 只换版本号（特性位那个字节留着）、连特性位一起去掉再换版本号：前面的哪个版本都读不成。
        for version in (0..9).filter(|v| *v != 5) {
            let mut old = bytes.clone();
            old[4] = version;
            assert!(decode(&old).is_err(), "{version}");
            old.remove(5);
            assert!(decode(&old).is_err(), "{version}");
        }
        // 去掉特性位、标成版本 4，别的都合规矩（带一个数组、带一条理由）：读完了对一遍，取的是文字的下标，不收。
        let mut q = p.clone();
        q.locals.push(Local { name: String::new(), ty: Ty::array(Ty::Int, 2), mutable: false });
        q.proofs.push(Proof { node: 0, what: What::Upper, mu: 1, terms: Vec::new() });
        let mut old = encode(&q).unwrap();
        assert_eq!(decode(&old), Ok(q));
        old.remove(5);
        for version in [4, 7] {
            old[4] = version;
            // 版本 7 后面还要一张不变式表：补一张空的，换回来的时候拿掉。
            old.extend((version == 7).then_some(0));
            assert!(decode(&old).unwrap_err().msg.contains("版本 9 以前的程序包里不能按字节看文字（对文字取下标）"), "{version}: {:?}", decode(&old));
        }
        // 特性位：不认识的位不收；“按字节看文字”“自己定义了类型”这两位至少有一位是 1。
        for (flags, why) in [(0, "没有用到的要写成前面的版本"), (1, "没有用到的要写成前面的版本"), (8, "不认识的特性位"), (0x0a, "不认识的特性位"), (0x82, "不认识的特性位"), (0xff, "不认识的特性位")] {
            let mut odd = bytes.clone();
            odd[5] = flags;
            assert!(decode(&odd).unwrap_err().msg.contains(why), "{flags}: {:?}", decode(&odd));
        }
        // 写了“自己定义了类型”那一位，后面就得跟着类型表：这里没有，读不成。
        for flags in [4, 6, 7] {
            let mut odd = bytes.clone();
            odd[5] = flags;
            assert!(decode(&odd).is_err(), "{flags}");
        }
        // 两位都是 1：关系里算上了可变变量的，最后多一张不变式表（可以是空的）；没有这张表就是缺字节。
        let mut both = bytes.clone();
        both[5] = 3;
        assert!(decode(&both).is_err());
        both.push(0);
        let mut moving = p.clone();
        moving.moving = true;
        assert_eq!((moving.version(), moving.flags()), (9, FLAG_MOVING | FLAG_BYTES));
        assert_eq!(decode(&both), Ok(moving.clone()));
        assert_eq!(encode(&moving).unwrap(), both);
        // 不变式和“过了赋值还成立”的理由照旧只有算上可变变量的能带。
        let mut q = p.clone();
        q.proofs.push(Proof { node: 0, what: What::Kept(0), mu: 1, terms: Vec::new() });
        assert_eq!(encode(&q), None);
        q.moving = true;
        assert_eq!(decode(&encode(&q).unwrap()), Ok(q));
        // 版本 9 而哪里都没有按字节看文字：同一个程序的另一种写法，不收。
        let mut q = tiny();
        q.proofs.push(Proof { node: 0, what: What::Upper, mu: 1, terms: Vec::new() });
        let mut none = encode(&q).unwrap();
        assert_eq!(none[4], 3);
        none[4] = 9;
        none.insert(5, 2);
        assert!(decode(&none).unwrap_err().msg.contains("至少要有一处按字节看文字"), "{:?}", decode(&none));
        // 对数组取下标不算：还是版本 4。
        assert_eq!((with_array().version(), with_array().uses_bytes()), (4, false));

        // 问长度、切一段：名字认得，前面的版本里也不能用。
        let p = with_bytes(true);
        let bytes = encode(&p).unwrap();
        assert!(bytes.starts_with(b"WYE\0\x09\x02\x01t"));
        assert_eq!(decode(&bytes), Ok(p.clone()));
        let mut q = p.clone();
        q.proofs.push(Proof { node: 0, what: What::Upper, mu: 1, terms: Vec::new() });
        let mut old = encode(&q).unwrap();
        old.remove(5);
        old[4] = 3;
        assert!(decode(&old).unwrap_err().msg.contains("版本 9 以前的程序包里不能用 Str.len"), "{:?}", decode(&old));
        for f in [Func::StrLen, Func::StrSubstr] {
            assert!(f.bytes());
            let mut q = tiny();
            q.body.stmts.push(Stmt::Expr(Expr { ty: Ty::Int, kind: ExprKind::Call(f, Vec::new()), at: At::default() }));
            assert_eq!(q.version(), 9);
            let mut old = encode(&q).unwrap();
            assert!(decode(&old).is_ok());
            old.remove(5);
            for version in [0, 1, 2, 3, 4, 7] {
                old[4] = version;
                assert!(decode(&old).is_err(), "{version}");
            }
            old[4] = 3;
            assert!(decode(&old).unwrap_err().msg.contains("版本 9 以前的程序包里不能用 Str."), "{:?}", decode(&old));
        }
        assert_eq!(Func::ALL.iter().filter(|f| f.bytes()).count(), 2);

        // 这样的修复是版本 10：版本 6 的样子，版本号后面多一个字节。
        let plain = tiny_fix();
        let mut fix = plain.clone();
        let at = At::default();
        fix.locals.push(Local { name: String::new(), ty: Ty::Str, mutable: false });
        let asks = Expr { ty: Ty::Int, kind: ExprKind::Call(Func::StrLen, vec![Expr { ty: Ty::Str, kind: ExprKind::Local(1), at }]), at };
        fix.body.stmts.push(Stmt::Expr(asks));
        assert_eq!((fix.version(), fix.flags()), (10, FLAG_BYTES));
        let bytes = encode(&fix).unwrap();
        assert!(bytes.starts_with(b"WYE\0\x0a\x02\x01t\0\0\x01\x02/a\0"), "{bytes:?}");
        assert_eq!(decode(&bytes), Ok(fix.clone()));
        assert_eq!(decode(&bytes).unwrap().ret, Ty::Outcome);
        // 修复标成版本 9、检查标成版本 10：都读不成。去掉特性位标成版本 6：不能用 Str.len。
        let mut odd = bytes.clone();
        odd[4] = 9;
        assert!(decode(&odd).is_err());
        let mut odd = encode(&p).unwrap();
        odd[4] = 10;
        assert!(decode(&odd).is_err());
        let mut old = bytes.clone();
        old.remove(5);
        old[4] = 6;
        assert!(decode(&old).unwrap_err().msg.contains("版本 9 以前的程序包里不能用 Str.len"), "{:?}", decode(&old));
    }

    /// 自己定义了类型的最小的包：`struct A { Int, Str }`、`enum B { .0(A), .1 }`，造一个 B，再对着它走一遍、取一个成员。
    fn with_types() -> Program {
        let at = At::default();
        let v = |fields: Vec<Ty>| VariantDef { name: String::new(), fields, names: Vec::new() };
        let a = Arc::new(TypeDef::new(0, "", false, vec![v(vec![Ty::Int, Ty::Str])]).unwrap());
        let b = Arc::new(TypeDef::new(1, "", false, vec![v(vec![Ty::Def(a.clone())]), v(Vec::new())]).unwrap());
        let (ta, tb) = (Ty::Def(a.clone()), Ty::Def(b.clone()));
        let int = |kind| Expr { ty: Ty::Int, kind, at };
        let mut p = tiny();
        p.types = vec![a, b];
        p.locals.push(Local { name: String::new(), ty: tb.clone(), mutable: false });
        p.locals.push(Local { name: String::new(), ty: ta.clone(), mutable: false });
        let inner = Expr { ty: ta.clone(), kind: ExprKind::Make(Variant::Of(0), vec![int(ExprKind::Int(1)), Expr { ty: Ty::Str, kind: ExprKind::Str("a".into()), at }]), at };
        p.body.stmts.push(Stmt::Let { pat: Pat::Bind(0), init: Expr { ty: tb.clone(), kind: ExprKind::Make(Variant::Of(0), vec![inner]), at }, else_: None });
        let part = int(ExprKind::Field(Box::new(Expr { ty: ta, kind: ExprKind::Local(1), at }), Field::Part(0)));
        let arms = vec![Arm { pat: Pat::Variant(Variant::Of(0), vec![Pat::Bind(1)]), guard: None, body: part }, Arm { pat: Pat::Variant(Variant::Of(1), Vec::new()), guard: None, body: int(ExprKind::Int(0)) }];
        p.body.stmts.push(Stmt::Expr(int(ExprKind::Match(Box::new(Expr { ty: tb, kind: ExprKind::Local(0), at }), arms))));
        p
    }

    /// 自己定义了类型的程序：版本 9，特性位里多一位，特性位后面紧跟着类型表。名字一个都不进包。
    #[test]
    fn defining_types_sets_a_flag_and_brings_a_table() {
        let p = with_types();
        assert_eq!((p.version(), p.flags(), p.uses_types(), p.uses_bytes()), (9, FLAG_TYPES, true, false));
        let bytes = encode(&p).unwrap();
        let mut want = b"WYE\0".to_vec();
        want.push(9); // 版本
        want.push(4); // 特性位：只有“自己定义了类型”那一位
        want.push(2); // 类型表：两个
        want.extend([1, 2, 0, 2]); // 第 0 个：一种情况，两个成员，Int、Str
        want.extend([2, 1, 16, 0, 0]); // 第 1 个：两种情况；头一种带一个成员，是第 0 个类型；第二种不带
        want.extend([1, b't', 0, 0, 0, 0, 1, 1, 0, 1]); // 名字和契约，同上
        want.extend([2, 16, 1, 0, 16, 0, 0]); // 两个变量：第 1 个类型、第 0 个类型；都不可变
        want.push(0); // 函数表：空的也要写
        want.extend([5, 2]); // 程序体：Finding，两句话
        want.extend([0, 1, 0]); // let，没有 else；模式是第 0 个变量
        want.extend([16, 1, 5, 0, 0, 1]); // 值：第 1 个类型，造一个值，空名字 + 第 0 种情况，一个成员
        want.extend([16, 0, 5, 0, 0, 2]); // 成员：第 0 个类型，造一个值，空名字 + 第 0 种情况，两个成员
        want.extend([0, 0, 2, 2, 1, 1, b'a']); // 数字 1、文字 "a"
        want.extend([5, 0, 13]); // 一个表达式：Int，match
        want.extend([16, 1, 3, 0]); // 对的是第 0 个变量
        want.push(2); // 两支
        want.extend([5, 0, 0, 1, 1, 1, 0]); // 模式：空名字 + 第 0 种情况，一个成员放进第 1 个变量；没有条件
        want.extend([0, 6, 0, 0, 16, 0, 3, 1]); // Int，取成员，空名字 + 第 0 个，从第 1 个变量上
        want.extend([5, 0, 1, 0, 0]); // 模式：空名字 + 第 1 种情况，不带成员；没有条件
        want.extend([0, 0, 0]); // 数字 0
        want.extend([1, 5, 4, 13]);
        want.extend(b"Finding::pass");
        want.push(0);
        want.push(0); // 理由表：可以是空的
        assert_eq!(bytes, want);
        assert_eq!(decode(&bytes), Ok(p.clone()));
        for cut in 0..bytes.len() {
            assert!(decode(&bytes[..cut]).is_err(), "{cut}");
        }
        // 读出来的定义没有名字，印出来是编号。
        assert_eq!(decode(&bytes).unwrap().locals[0].ty.to_string(), "类型#1");
        // 去掉特性位和类型表，标成前面的版本：类型、变体、成员一样都不认。
        for version in (0..9).filter(|v| *v != 5) {
            let mut old = bytes.clone();
            old.drain(5..16);
            old[4] = version;
            assert!(decode(&old).is_err(), "{version}");
        }
        // 只写“按字节看文字”那一位（类型表也去掉）：自己定义的类型不认。
        let mut odd = bytes.clone();
        odd.drain(6..16);
        odd[5] = 2;
        assert!(decode(&odd).unwrap_err().msg.contains("不认识的类型"), "{:?}", decode(&odd));
        // 两位都写，哪里都没有按字节看文字：同一个程序的另一种写法，不收。
        let mut odd = bytes.clone();
        odd[5] = 6;
        assert!(decode(&odd).unwrap_err().msg.contains("至少要有一处按字节看文字"), "{:?}", decode(&odd));
        // 真的两样都用了的：两位都是 1。
        let mut both = p.clone();
        both.locals.push(Local { name: String::new(), ty: Ty::Str, mutable: false });
        both.body.stmts.push(Stmt::Expr(Expr { ty: Ty::Int, kind: ExprKind::Index(2, Box::new(Expr { ty: Ty::Int, kind: ExprKind::Int(0), at: At::default() })), at: At::default() }));
        assert_eq!((both.version(), both.flags()), (9, FLAG_BYTES | FLAG_TYPES));
        assert_eq!(decode(&encode(&both).unwrap()), Ok(both.clone()));
        // 只写了类型那一位的包里不能按字节看文字。
        let mut odd = encode(&both).unwrap();
        odd[5] = 4;
        assert!(decode(&odd).unwrap_err().msg.contains("没有写按字节看文字那一位"), "{:?}", decode(&odd));
        // 加上“关系里算上了可变变量”：最后多一张不变式表。
        let mut moving = p.clone();
        moving.moving = true;
        assert_eq!((moving.version(), moving.flags()), (9, FLAG_MOVING | FLAG_TYPES));
        assert_eq!(decode(&encode(&moving).unwrap()), Ok(moving));

        // 类型表不成样子的：空的、太多、提到自己、提到后面的、成员不是数据、一种情况都没有。
        let table = |table: &[u8]| {
            let mut odd = bytes[..6].to_vec();
            odd.extend(table);
            odd.extend(&bytes[16..]);
            decode(&odd).unwrap_err().msg
        };
        assert!(table(&[0]).contains("类型表却是空的"));
        assert!(table(&[33]).contains("最多 32 种"));
        assert!(table(&[2, 1, 2, 0, 16, 0, 2, 1, 16, 0, 0]).contains("只能提到排在前面的"));
        assert!(table(&[2, 1, 2, 0, 16, 1, 2, 1, 16, 0, 0]).contains("只能提到排在前面的"));
        assert!(table(&[2, 1, 2, 0, 13, 0, 3, 2, 1, 16, 0, 0]).contains("第 0 个类型不成样子（NotData(0, 1)）"));
        assert!(table(&[2, 1, 2, 0, 5, 2, 1, 16, 0, 0]).contains("NotData(0, 1)"));
        assert!(table(&[2, 0, 2, 1, 16, 0, 0]).contains("第 0 个类型不成样子（Empty）"));
        assert!(table(&[2, 1, 0, 2, 1, 16, 0, 0]).contains("Empty"));
        // 编号对不上的类型表写不出来。
        let mut q = p.clone();
        q.types.swap(0, 1);
        assert_eq!(encode(&q), None);
        let mut q = p.clone();
        q.types.remove(0);
        assert_eq!(encode(&q), None);

        // 这样的修复是版本 10。
        let mut fix = tiny_fix();
        fix.types = p.types[..1].to_vec();
        fix.locals.push(Local { name: String::new(), ty: Ty::Def(p.types[0].clone()), mutable: false });
        assert_eq!((fix.version(), fix.flags()), (10, FLAG_TYPES));
        let packed = encode(&fix).unwrap();
        assert!(packed.starts_with(b"WYE\0\x0a\x04\x01\x01\x02\x00\x02\x01t"), "{packed:?}");
        assert_eq!(decode(&packed), Ok(fix));
    }

    #[test]
    fn arrays_make_it_version_four() {
        let p = with_array();
        let bytes = encode(&p).unwrap();
        let mut want = b"WYE\0".to_vec();
        want.push(4); // 版本
        want.extend([1, b't', 0, 0, 0, 0, 1, 1, 0, 1]); // 名字和契约，同上
        want.extend([1, 13, 0, 2, 0]); // 一个变量：数组，成员是 Int，最多 2 个；不可变
        want.push(0); // 函数表：空的也要写
        want.extend([5, 2]); // 程序体：Finding，两句话
        want.extend([0, 1, 0]); // let，没有 else；模式是第 0 个变量
        want.extend([13, 0, 2, 18, 2]); // 值：数组类型，造数组，两个成员
        want.extend([0, 0, 14, 0, 0, 16]); // 数字 7、数字 8
        want.extend([5, 3, 11]); // 一个表达式：Unit，没有 else 的 if
        want.extend([1, 8, 2, b'=', b'=']); // 条件：Bool，==
        want.extend([0, 19, 0]); // 左边：Int，取第 0 个变量的下标
        want.extend([0, 0, 2]); // 下标：数字 1
        want.extend([0, 0, 16]); // 右边：数字 8
        want.extend([3, 0, 0]); // if 的块：Unit，空的
        want.extend([1, 5, 4, 13]);
        want.extend(b"Finding::pass");
        want.push(0);
        want.push(0); // 理由表：可以是空的
        assert_eq!(bytes, want);
        assert_eq!(decode(&bytes), Ok(p.clone()));
        for cut in 0..bytes.len() {
            assert!(decode(&bytes[..cut]).is_err(), "{cut}");
        }
        // 标成前面的版本：不认识数组的类型。
        for version in 0..4 {
            let mut old = bytes.clone();
            old[4] = version;
            assert!(decode(&old).is_err(), "{version}");
        }
        let mut old = bytes.clone();
        old[4] = 3;
        assert!(decode(&old).unwrap_err().msg.contains("不认识的类型"));
        // 版本 4 而哪里都没有数组：同一个程序的另一种写法，不收。
        let mut q = tiny();
        q.proofs.push(Proof { node: 0, what: What::Upper, mu: 1, terms: Vec::new() });
        let mut none = encode(&q).unwrap();
        assert_eq!(none[4], 3);
        none[4] = 4;
        assert!(decode(&none).unwrap_err().msg.contains("至少要有一处用到数组"), "{:?}", decode(&none));
        // 说下标的理由只有这个版本认得。
        let mut q = p.clone();
        q.proofs.push(Proof { node: 4, what: What::Index, mu: 1, terms: Vec::new() });
        let with_proof = encode(&q).unwrap();
        assert!(with_proof.ends_with(&[1, 4, 5, 1, 0]));
        assert_eq!(decode(&with_proof), Ok(q));
        let mut odd = with_proof.clone();
        let at = odd.len() - 3;
        odd[at] = 6;
        assert!(decode(&odd).unwrap_err().msg.contains("不认识的理由"));
        // 收成数组、问长度，前面的版本里不能用。
        for f in [Func::SeqCollect, Func::ArrayLen] {
            let mut q = tiny();
            q.body.stmts.push(Stmt::Expr(Expr { ty: Ty::Int, kind: ExprKind::Call(f, Vec::new()), at: At::default() }));
            let old = encode(&q).unwrap();
            assert_eq!(old[4], 0);
            assert!(decode(&old).unwrap_err().msg.contains("以前的程序包里不能用"), "{:?}", decode(&old));
        }
    }

    #[test]
    fn unknown_names_and_bottomless_nesting_are_refused() {
        let good = encode(&tiny()).unwrap();
        let at = good.windows(4).position(|w| w == b"pass").unwrap();
        let mut bad = good.clone();
        bad[at..at + 4].copy_from_slice(b"\x1b[2J");
        let msg = decode(&bad).unwrap_err().msg;
        assert!(msg.contains("没有这个函数") && !msg.contains('\x1b'), "{msg}");

        let nest = |n: usize| {
            let mut p = tiny();
            let one = || Box::new(Expr { ty: Ty::Int, kind: ExprKind::Int(1), at: At::default() });
            let deep = (0..n).fold(one(), |e, _| Box::new(Expr { ty: Ty::Int, kind: ExprKind::Unary(UnOp::Neg, e), at: At::default() }));
            p.body.tail = Some(deep);
            encode(&p).unwrap()
        };
        // 块 1 层、最里面的数字 1 层，中间最多 MAX_NEST - 2 层。
        assert!(decode(&nest(MAX_NEST as usize - 2)).is_ok());
        assert!(decode(&nest(MAX_NEST as usize - 1)).unwrap_err().msg.contains("太深"));
        // 类型套得太深。
        let mut p = tiny();
        p.locals.push(Local { name: String::new(), ty: (0..MAX_TY_DEPTH).fold(Ty::Int, |t, _| Ty::option(t)), mutable: false });
        assert!(decode(&encode(&p).unwrap()).unwrap_err().msg.contains("类型套得太深"));
        // 声称有 2^64 - 1 项的一串东西：读到结尾就停。
        let mut huge = b"WYE\0\0\x01t".to_vec();
        huge.extend([0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01]);
        assert!(decode(&huge).unwrap_err().msg.contains("不完整"));
        assert!(decode(&vec![0; MAX_PACK + 1]).unwrap_err().msg.contains("最多"));
    }
}
