//! 程序带来的理由，这里只核对，不找。
//!
//! 范围一次只说一个变量：`lo` 在 0 到 100 之间。它说不出 `lo <= hi`。所以走程序的时候另外记一摞关系，
//! 每一条都是“某个一次式子 ≤ 0”：条件里的比较、`let x = 式子`、`for i in a..b`、函数契约里写的关系。
//! 这一摞是这里自己照着程序记的，不是程序包给的。
//!
//! 一条理由（[`wye_core::ir::Proof`]）说的是：把要估的式子乘上 `mu`，再减去摞里某几条关系各乘上一个正数。
//! 关系都 ≤ 0，乘数都是正的，所以 `mu × 式子` 不会超过减完剩下的那个式子；剩下的变量各取范围里最不利的一头，就是上界。
//! 核对只有乘法、加法和一次除法，没有搜索。理由是写程序的那一侧搜出来的，这里一概不信：
//! 乘数给错了，算出来的上界只会变松或者干脆没有，不会变成假的；指到摞外面去、写得不成样子的，整个程序拒掉。
//!
//! 程序写明“关系里算上可变的变量”的（`Program::moving`），可变的 `Int` 变量也读进式子里；提到它的关系只到它下一次被赋值为止
//! （`bounds.rs` 里作废）。这样的程序还能带不变式（[`wye_core::ir::Invariant`]）：挂在循环上的关系，同样只核对，不找。
//!
//! 缓冲区（S24，放在可变变量里的数组）：在式子里它代表“现在有几个成员”，是一个只会变大的数。用了缓冲区的程序
//! 只有算上可变变量的那一种写法。

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};

use wye_core::ir::{BinOp, Expr, ExprKind, Invariant, LocalId, Program, Proof, UnOp, What};
use wye_core::rules::{MAX_INVARIANTS, MAX_PROOFS, MAX_TERMS};
use wye_core::stdlib::Func;
use wye_core::ty::Ty;
use wye_core::walk;

/// 一次式子：`Σ 系数 × 变量 + flat`。变量是 `Int` 变量（可变的只在 `Program::moving` 的程序里算），
/// 放着数组的变量（那说的是数组有几个成员；缓冲区的话，是它现在有几个），或者放着文字的不可变变量（它有多少字节）；系数是 0 的不留。
#[derive(Clone, Default, PartialEq)]
pub(crate) struct Form {
    pub parts: BTreeMap<LocalId, i128>,
    pub flat: i128,
}

impl Form {
    pub fn number(n: i128) -> Form {
        Form { parts: BTreeMap::new(), flat: n }
    }

    pub fn variable(id: LocalId) -> Form {
        Form { parts: BTreeMap::from([(id, 1)]), flat: 0 }
    }

    /// `self + times × other`。数大到装不下，或者变量超过 [`MAX_TERMS`] 个，就没有结果。
    pub fn add(&self, other: &Form, times: i128) -> Option<Form> {
        let mut out = self.clone();
        for (id, c) in &other.parts {
            let more = c.checked_mul(times)?;
            let sum = out.parts.get(id).copied().unwrap_or(0).checked_add(more)?;
            if sum == 0 {
                out.parts.remove(id);
            } else {
                out.parts.insert(*id, sum);
            }
        }
        out.flat = out.flat.checked_add(other.flat.checked_mul(times)?)?;
        (out.parts.len() <= MAX_TERMS).then_some(out)
    }

    pub fn scaled(&self, times: i128) -> Option<Form> {
        Form::default().add(self, times)
    }

    pub fn moved(mut self, by: i128) -> Option<Form> {
        self.flat = self.flat.checked_add(by)?;
        Some(self)
    }
}

/// 把表达式读成一次式子：数字、`Int` 变量、数组变量和不可变的文字变量的 `.len()`、取负、加、减、和一个数字相乘。别的都读不成。
/// 可变的变量只在程序写明关系里算上它们的时候才读得成。读的只是式子的样子，和变量现在在什么范围里没有关系。
pub(crate) fn form(p: &Program, e: &Expr) -> Option<Form> {
    if e.ty != Ty::Int {
        return None;
    }
    match &e.kind {
        ExprKind::Int(n) => Some(Form::number(i128::from(*n))),
        ExprKind::Local(id) => {
            let l = p.locals.get(*id as usize)?;
            (l.ty == Ty::Int && (!l.mutable || p.moving)).then(|| Form::variable(*id))
        }
        // 放数组的不可变变量：数组造出来就不变，它有几个成员，走到哪里都是同一个数。
        // 可变的变量里的数组是缓冲区（第一层核对过），成员的个数会变：和可变的整数一样，只在算上可变变量的程序里读得成。
        ExprKind::Call(Func::ArrayLen, args) => match args.as_slice() {
            [Expr { kind: ExprKind::Local(id), .. }] => {
                let l = p.locals.get(*id as usize)?;
                (matches!(l.ty, Ty::Array(..)) && (!l.mutable || p.moving)).then(|| Form::variable(*id))
            }
            _ => None,
        },
        // 文字也一样（S22）：不可变的变量里那段文字有多少字节，走到哪里都是同一个数。可变的不算。
        ExprKind::Call(Func::StrLen, args) => match args.as_slice() {
            [Expr { kind: ExprKind::Local(id), .. }] => {
                let l = p.locals.get(*id as usize)?;
                (!l.mutable && l.ty == Ty::Str).then(|| Form::variable(*id))
            }
            _ => None,
        },
        ExprKind::Unary(UnOp::Neg, inner) => form(p, inner)?.scaled(-1),
        ExprKind::Binary(BinOp::Add, a, b) => form(p, a)?.add(&form(p, b)?, 1),
        ExprKind::Binary(BinOp::Sub, a, b) => form(p, a)?.add(&form(p, b)?, -1),
        ExprKind::Binary(BinOp::Mul, a, b) => {
            let (x, y) = (form(p, a)?, form(p, b)?);
            match (x.parts.is_empty(), y.parts.is_empty()) {
                (true, _) => y.scaled(x.flat),
                (false, true) => x.scaled(y.flat),
                (false, false) => None,
            }
        }
        _ => None,
    }
}

/// `系数 × 一个在 lo 到 hi 之间的数` 最大是多少。要用的那一头顶着 `Int` 的边，就当不知道。
pub(crate) fn edge(coef: i128, (lo, hi): (i64, i64)) -> Option<i128> {
    if coef > 0 {
        (hi != i64::MAX).then(|| coef.checked_mul(i128::from(hi)))?
    } else if coef < 0 {
        (lo != i64::MIN).then(|| coef.checked_mul(i128::from(lo)))?
    } else {
        Some(0)
    }
}

/// 式子最大是多少。哪个变量不知道，整个就不知道。
pub(crate) fn most(f: &Form, span: &dyn Fn(LocalId) -> (i64, i64)) -> Option<i128> {
    f.parts.iter().try_fold(f.flat, |sum, (id, c)| sum.checked_add(edge(*c, span(*id))?))
}

/// 照理由做减法：`mu × f − Σ 乘数 × 关系`。`known` 按理由里的编号给出那条关系：这一段代码里到现在记下的、还算数的，
/// 或者正起着作用的不变式；给不出来就是理由写错了。
pub(crate) fn weigh<'f>(f: &Form, known: &dyn Fn(u32) -> Option<&'f Form>, mu: u64, terms: &[(u32, u64)]) -> Result<Form, String> {
    if mu == 0 || terms.iter().any(|(_, times)| *times == 0) {
        return Err("理由里有乘数是 0".into());
    }
    if terms.len() > MAX_TERMS {
        return Err("理由里用的关系太多".into());
    }
    if terms.windows(2).any(|pair| pair[0].0 >= pair[1].0) {
        return Err("理由里用的关系没有按先后排".into());
    }
    let big = || "理由里的数太大".to_string();
    let mut left = f.scaled(i128::from(mu)).ok_or_else(big)?;
    for (index, times) in terms {
        let Some(fact) = known(*index) else { return Err("理由用到一条还不知道的关系".into()) };
        left = left.add(fact, -i128::from(*times)).ok_or_else(big)?;
    }
    Ok(left)
}

/// 程序带来的理由，按（第几个表达式，说的是什么）找得到；带来的不变式，按挂在哪个循环上找得到。顺带记着哪几条用过。
pub(crate) struct Notes<'a> {
    proofs: &'a [Proof],
    invariants: &'a [Invariant],
    /// 每个表达式是第几个。程序不带理由、也不带不变式的时候是空的：那样走程序时就不记关系。
    ids: HashMap<*const Expr, u32>,
    used: RefCell<Vec<bool>>,
    /// 哪几条不变式被理由用过。
    cited: RefCell<Vec<bool>>,
}

impl<'a> Notes<'a> {
    pub fn read(p: &'a Program) -> Result<Notes<'a>, String> {
        let ids = if p.proofs.is_empty() && p.invariants.is_empty() { HashMap::new() } else { walk::numbering(p) };
        if p.proofs.len() > MAX_PROOFS {
            return Err("理由太多".into());
        }
        // 从小到大排，一个地方的一件事只有一条：一个程序只有一种写法。
        if p.proofs.windows(2).any(|pair| (pair[0].node, pair[0].what) >= (pair[1].node, pair[1].what)) {
            return Err("理由没有按先后排，或者有重复的".into());
        }
        if p.proofs.iter().any(|proof| proof.node as usize >= ids.len()) {
            return Err("有一条理由说的表达式不在程序里".into());
        }
        if p.proofs.iter().any(|proof| matches!(proof.what, What::Kept(k) if k as usize >= p.invariants.len())) {
            return Err("有一条理由说的不变式不在表里".into());
        }
        if !p.moving && !p.invariants.is_empty() {
            return Err("关系里不算可变变量的程序，不能带不变式".into());
        }
        // 缓冲区的长度是个会变的数：用了它的程序只有算上可变变量的那一种写法。
        let buffers = p.uses_buffers();
        if buffers && !p.moving {
            return Err("用了缓冲区的程序，关系里要算上可变的变量".into());
        }
        // 不带理由的话，算不算可变变量没有两样：那样的程序只有不算的那一种写法。
        if p.moving && p.proofs.is_empty() && !buffers {
            return Err("关系里算上了可变的变量，却一条理由也没有带".into());
        }
        if p.invariants.len() > MAX_INVARIANTS {
            return Err("不变式太多".into());
        }
        if p.invariants.windows(2).any(|pair| (pair[0].node, &pair[0].terms, pair[0].constant) >= (pair[1].node, &pair[1].terms, pair[1].constant)) {
            return Err("不变式没有按先后排，或者有重复的".into());
        }
        for inv in &p.invariants {
            if inv.node as usize >= ids.len() {
                return Err("有一条不变式挂的地方不在程序里".into());
            }
            // 各项按变量排、不重复、系数不是 0；说的只能是整数变量，放数组的变量（它的长度；可变的就是缓冲区），或者放文字的不可变变量（它的字节数）。
            let sorted = inv.terms.windows(2).all(|pair| pair[0].0 < pair[1].0);
            let numbers = inv.terms.iter().all(|(id, c)| *c != 0 && p.locals.get(*id as usize).is_some_and(|l| l.ty == Ty::Int || matches!(l.ty, Ty::Array(..)) || (!l.mutable && l.ty == Ty::Str)));
            if inv.terms.is_empty() || inv.terms.len() > MAX_TERMS || !sorted || !numbers {
                return Err("有一条不变式写得不成样子".into());
            }
        }
        Ok(Notes { proofs: &p.proofs, invariants: &p.invariants, ids, used: RefCell::new(vec![false; p.proofs.len()]), cited: RefCell::new(vec![false; p.invariants.len()]) })
    }

    /// 有没有理由、不变式要核对。没有的话，什么关系都不用记。
    pub fn on(&self) -> bool {
        !self.proofs.is_empty() || !self.invariants.is_empty()
    }

    /// 挂在这个循环上的不变式是表里的哪几条。`at` 是 `for i in a..b` 的 `b`，或者 `for x in 式子` 的那个式子。
    pub fn held_on(&self, at: &Expr) -> std::ops::Range<usize> {
        let Some(node) = self.ids.get(&std::ptr::from_ref(at)) else { return 0..0 };
        self.invariants.partition_point(|inv| inv.node < *node)..self.invariants.partition_point(|inv| inv.node <= *node)
    }

    pub fn invariant(&self, k: usize) -> Option<&'a Invariant> {
        self.invariants.get(k)
    }

    /// 正式的一遍里，有一条理由用到了第 `k` 条不变式。
    pub fn cite(&self, k: u32) {
        if let Some(slot) = self.cited.borrow_mut().get_mut(k as usize) {
            *slot = true;
        }
    }

    /// `e` 上说 `what` 的那一条。`count` 是说这是正式的一遍，记下它被查过。
    pub fn find(&self, e: &Expr, what: What, count: bool) -> Option<&'a Proof> {
        let node = *self.ids.get(&std::ptr::from_ref(e))?;
        let at = self.proofs.binary_search_by_key(&(node, what), |proof| (proof.node, proof.what)).ok()?;
        if count {
            self.used.borrow_mut()[at] = true;
        }
        Some(&self.proofs[at])
    }

    /// `e` 是一句赋值的右边：挂在它上面、说“第几条不变式过了这一句还成立”的理由，是第几条到第几条。
    /// 理由按（第几个表达式，说的是什么）排，这一种排在同一个表达式的最后。
    pub fn kept_on(&self, e: &Expr) -> std::ops::Range<usize> {
        let Some(node) = self.ids.get(&std::ptr::from_ref(e)) else { return 0..0 };
        self.proofs.partition_point(|proof| (proof.node, proof.what) < (*node, What::Kept(0)))..self.proofs.partition_point(|proof| proof.node <= *node)
    }

    /// 第 `at` 条理由；记下它被查过。
    pub fn proof(&self, at: usize) -> Option<&'a Proof> {
        if let Some(slot) = self.used.borrow_mut().get_mut(at) {
            *slot = true;
        }
        self.proofs.get(at)
    }

    /// 带来的理由、不变式都得用上：用不上的，不是挂错了地方，就是多余的。
    pub fn all_used(&self) -> Result<(), String> {
        if let Some(at) = self.used.borrow().iter().position(|used| !used) {
            return Err(format!("第 {at} 条理由没有用上"));
        }
        match self.cited.borrow().iter().position(|cited| !cited) {
            Some(at) => Err(format!("第 {at} 条不变式没有用上")),
            None => Ok(()),
        }
    }
}
