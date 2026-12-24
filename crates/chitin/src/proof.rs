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

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};

use wye_core::ir::{BinOp, Expr, ExprKind, LocalId, Program, Proof, UnOp, What};
use wye_core::rules::{MAX_PROOFS, MAX_TERMS};
use wye_core::stdlib::Func;
use wye_core::ty::Ty;
use wye_core::walk;

/// 一次式子：`Σ 系数 × 变量 + flat`。变量是不可变的 `Int` 变量，或者放着数组的变量（那说的是数组有几个成员）；系数是 0 的不留。
#[derive(Clone, Default)]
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

/// 把表达式读成一次式子：数字、不可变的 `Int` 变量、数组变量的 `.len()`、取负、加、减、和一个数字相乘。别的都读不成。
/// 读的只是式子的样子，和变量现在在什么范围里没有关系。
pub(crate) fn form(p: &Program, e: &Expr) -> Option<Form> {
    if e.ty != Ty::Int {
        return None;
    }
    match &e.kind {
        ExprKind::Int(n) => Some(Form::number(i128::from(*n))),
        ExprKind::Local(id) => {
            let l = p.locals.get(*id as usize)?;
            (!l.mutable && l.ty == Ty::Int).then(|| Form::variable(*id))
        }
        // 放数组的变量不可变（第一层核对过），数组自己也不变：它有几个成员，走到哪里都是同一个数。
        ExprKind::Call(Func::ArrayLen, args) => match args.as_slice() {
            [Expr { kind: ExprKind::Local(id), .. }] => {
                let l = p.locals.get(*id as usize)?;
                (!l.mutable && matches!(l.ty, Ty::Array(..))).then(|| Form::variable(*id))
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

/// 照理由做减法：`mu × f − Σ 乘数 × 关系`。`known` 是这一段代码里到现在记下的关系，理由里的编号指的是它。
pub(crate) fn weigh(f: &Form, known: &[Form], proof: &Proof) -> Result<Form, String> {
    if proof.mu == 0 || proof.terms.iter().any(|(_, times)| *times == 0) {
        return Err("理由里有乘数是 0".into());
    }
    if proof.terms.len() > MAX_TERMS {
        return Err("理由里用的关系太多".into());
    }
    if proof.terms.windows(2).any(|pair| pair[0].0 >= pair[1].0) {
        return Err("理由里用的关系没有按先后排".into());
    }
    let big = || "理由里的数太大".to_string();
    let mut left = f.scaled(i128::from(proof.mu)).ok_or_else(big)?;
    for (index, times) in &proof.terms {
        let Some(fact) = known.get(*index as usize) else { return Err("理由用到一条还不知道的关系".into()) };
        left = left.add(fact, -i128::from(*times)).ok_or_else(big)?;
    }
    Ok(left)
}

/// 程序带来的理由，按（第几个表达式，说的是什么）找得到；顺带记着哪几条用过。
pub(crate) struct Notes<'a> {
    proofs: &'a [Proof],
    /// 每个表达式是第几个。程序不带理由的时候是空的：那样走程序时就不记关系。
    ids: HashMap<*const Expr, u32>,
    used: RefCell<Vec<bool>>,
}

impl<'a> Notes<'a> {
    pub fn read(p: &'a Program) -> Result<Notes<'a>, String> {
        let ids = if p.proofs.is_empty() { HashMap::new() } else { walk::numbering(p) };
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
        Ok(Notes { proofs: &p.proofs, ids, used: RefCell::new(vec![false; p.proofs.len()]) })
    }

    /// 有没有理由要核对。没有的话，什么关系都不用记。
    pub fn on(&self) -> bool {
        !self.proofs.is_empty()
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

    /// 带来的理由都得用上：用不上的，不是挂错了地方，就是多余的。
    pub fn all_used(&self) -> Result<(), String> {
        match self.used.borrow().iter().position(|used| !used) {
            Some(at) => Err(format!("第 {at} 条理由没有用上")),
            None => Ok(()),
        }
    }
}
