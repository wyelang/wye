//! 一次式子、已知的关系、理由。
//!
//! 范围只会一个变量一个变量地说：`lo` 在 0 到 100 之间，`hi` 在 0 到 100 之间。它说不出 `lo <= hi`，
//! 所以 `hi - lo` 在它眼里可能是负的。这里补上变量之间的关系：程序里每写一次比较、每个 `let`、每个 `for`，
//! 都留下一条“某个一次式子 ≤ 0”。要用的时候，把几条已知的关系各乘上一个正数加起来，变量消掉了，剩下的就是要的结论。
//!
//! 找“各乘上多少”是搜索（[`search`]），搜出来的东西不可信；核对只是乘法和加法（[`combine`]），前端和几丁各做一遍。
//! 几丁那一份是另写的，两边共用的只有核心表示里 [`wye_core::ir::Proof`] 的格式和表达式的编号。

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use wye_core::ir::{BinOp, Expr, ExprKind, LocalId, Program, Proof, UnOp, What};
use wye_core::rules::{MAX_PROOFS, MAX_TERMS};
use wye_core::stdlib::Func;
use wye_core::ty::Ty;
use wye_core::walk;

/// 一次式子：几个变量各乘上系数，加上一个常数。变量只能是不可变的 `Int` 变量，或者放着数组的变量——那说的是数组的长度。
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub(crate) struct Lin {
    /// 按变量编号从小到大排，系数不是 0。
    pub terms: Vec<(LocalId, i128)>,
    pub k: i128,
}

impl Lin {
    pub fn constant(k: i128) -> Lin {
        Lin { terms: Vec::new(), k }
    }

    pub fn var(id: LocalId) -> Lin {
        Lin { terms: vec![(id, 1)], k: 0 }
    }

    pub fn coef(&self, id: LocalId) -> i128 {
        self.terms.binary_search_by_key(&id, |(v, _)| *v).map_or(0, |i| self.terms[i].1)
    }

    /// `self + by × other`。数大得装不下、项太多，就是 `None`。
    pub fn plus(&self, other: &Lin, by: i128) -> Option<Lin> {
        let mut terms = Vec::with_capacity(self.terms.len() + other.terms.len());
        let (mut a, mut b) = (self.terms.iter().peekable(), other.terms.iter().peekable());
        loop {
            let (id, c) = match (a.peek(), b.peek()) {
                (Some((x, c)), Some((y, _))) if x < y => (*x, *c),
                (Some((x, _)), Some((y, d))) if y < x => (*y, d.checked_mul(by)?),
                (Some((x, c)), Some((_, d))) => (*x, c.checked_add(d.checked_mul(by)?)?),
                (Some((x, c)), None) => (*x, *c),
                (None, Some((y, d))) => (*y, d.checked_mul(by)?),
                (None, None) => break,
            };
            if a.peek().is_some_and(|(x, _)| *x == id) {
                a.next();
            }
            if b.peek().is_some_and(|(y, _)| *y == id) {
                b.next();
            }
            if c != 0 {
                terms.push((id, c));
            }
        }
        (terms.len() <= MAX_TERMS).then_some(Lin { terms, k: self.k.checked_add(other.k.checked_mul(by)?)? })
    }

    pub fn times(&self, by: i128) -> Option<Lin> {
        Lin::default().plus(self, by)
    }

    pub fn shift(mut self, by: i128) -> Option<Lin> {
        self.k = self.k.checked_add(by)?;
        Some(self)
    }
}

/// 这个表达式写成一次式子。只认数字、不可变的 `Int` 变量、数组变量的 `.len()`、取负、加、减、乘一个数字；别的都是 `None`。
/// 只看式子的样子，不看变量现在的范围：同一个式子，走到哪里读出来都一样。
pub(crate) fn lin(program: &Program, e: &Expr) -> Option<Lin> {
    if e.ty != Ty::Int {
        return None;
    }
    match &e.kind {
        ExprKind::Int(v) => Some(Lin::constant(i128::from(*v))),
        ExprKind::Local(id) => program.locals.get(*id as usize).filter(|l| !l.mutable && l.ty == Ty::Int).map(|_| Lin::var(*id)),
        // 数组造出来就不变，放它的变量也不可变：它的长度和一个不可变的整数一样，走到哪里都是同一个数。
        ExprKind::Call(Func::ArrayLen, args) => match args.as_slice() {
            [Expr { kind: ExprKind::Local(id), .. }] => program.locals.get(*id as usize).filter(|l| !l.mutable && matches!(l.ty, Ty::Array(..))).map(|_| Lin::var(*id)),
            _ => None,
        },
        ExprKind::Unary(UnOp::Neg, inner) => lin(program, inner)?.times(-1),
        ExprKind::Binary(op @ (BinOp::Add | BinOp::Sub), a, b) => lin(program, a)?.plus(&lin(program, b)?, if *op == BinOp::Add { 1 } else { -1 }),
        ExprKind::Binary(BinOp::Mul, a, b) => {
            let (x, y) = (lin(program, a)?, lin(program, b)?);
            if x.terms.is_empty() {
                y.times(x.k)
            } else if y.terms.is_empty() {
                x.times(y.k)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// 一个数乘上系数最大是多少：系数是正的取它最大的时候，负的取最小的时候。
/// 那一头顶着 `Int` 的边，就是不知道——和循环的圈数一样，顶着边的范围不算范围。
pub(crate) fn worst(coef: i128, (lo, hi): (i64, i64)) -> Option<i128> {
    match coef {
        0 => Some(0),
        c if c > 0 => c.checked_mul(i128::from(hi)).filter(|_| hi != i64::MAX),
        c => c.checked_mul(i128::from(lo)).filter(|_| lo != i64::MIN),
    }
}

/// 式子最大是多少：每个变量取自己范围里最不利的那一头。有哪个变量那一头不知道，就是 `None`。
pub(crate) fn sup(form: &Lin, range: &dyn Fn(LocalId) -> (i64, i64)) -> Option<i128> {
    let mut sum = form.k;
    for (id, c) in &form.terms {
        sum = sum.checked_add(worst(*c, range(*id))?)?;
    }
    Some(sum)
}

/// 照一条理由把式子和已知的关系合起来：`mu × form − Σ 乘数 × 关系`。
///
/// 每条关系都 ≤ 0、每个乘数都 > 0，所以 `mu × form` 不超过合出来的这个式子。理由写得不成样子就是 `Err`。
pub(crate) fn combine(form: &Lin, facts: &[Lin], mu: u64, terms: &[(u32, u64)]) -> Result<Lin, &'static str> {
    const BIG: &str = "里面的数太大，算不下来";
    if mu == 0 || terms.iter().any(|(_, by)| *by == 0) {
        return Err("乘数不能是 0");
    }
    if terms.len() > MAX_TERMS {
        return Err("用到的关系太多");
    }
    if terms.windows(2).any(|w| w[0].0 >= w[1].0) {
        return Err("用到的关系没有按先后排");
    }
    let mut out = form.times(i128::from(mu)).ok_or(BIG)?;
    for (index, by) in terms {
        let fact = facts.get(*index as usize).ok_or("它用到的那条关系，走到这里还不知道")?;
        out = out.plus(fact, -i128::from(*by)).ok_or(BIG)?;
    }
    Ok(out)
}

/// 找到的一条理由，和照它算出来式子不超过多少。
pub(crate) struct Found {
    pub bound: i128,
    pub mu: u64,
    pub terms: Vec<(u32, u64)>,
}

/// 最多看这么多条离得最近的关系，最多连着消这么多次变量。
const NEAR: usize = 256;
const DEPTH: usize = 8;

/// 找一条理由，让 `form` 的上界尽量小。
///
/// 办法是一个变量一个变量地消：式子里某个变量的系数是正的，就找一条那个变量系数也是正的关系，配好倍数减掉。
/// 一层一层往外搜，先找到的是用得最少的。这是搜索，可能找不到、可能找到的不是最好的——都不要紧，
/// 找出来的理由还要照 [`combine`] 核对一遍才算数。`work` 是还能花多少力气，花完就停。
pub(crate) fn search(form: &Lin, facts: &[Lin], range: &dyn Fn(LocalId) -> (i64, i64), work: &Cell<u64>) -> Option<Found> {
    struct State {
        mu: i128,
        form: Lin,
        by: BTreeMap<u32, i128>,
        depth: usize,
    }
    let skip = facts.len().saturating_sub(NEAR);
    let mut best: Option<Found> = None;
    let mut seen = HashSet::new();
    let mut queue = VecDeque::new();
    seen.insert((1, form.clone()));
    queue.push_back(State { mu: 1, form: form.clone(), by: BTreeMap::new(), depth: 0 });
    while let Some(state) = queue.pop_front() {
        if let Some(bound) = sup(&state.form, range).map(|most| most.div_euclid(state.mu)) {
            if best.as_ref().is_none_or(|b| bound < b.bound) {
                // 乘数一起约到最小。
                let common = state.by.values().fold(state.mu, |g, by| gcd(g, *by));
                let terms: Option<Vec<(u32, u64)>> = state.by.iter().map(|(index, by)| Some((*index, u64::try_from(by / common).ok()?))).collect();
                if let (Ok(mu), Some(terms)) = (u64::try_from(state.mu / common), terms) {
                    best = Some(Found { bound, mu, terms });
                }
            }
        }
        if state.depth == DEPTH || state.by.len() == MAX_TERMS {
            continue;
        }
        for (id, c) in &state.form.terms {
            for (index, fact) in facts.iter().enumerate().skip(skip) {
                if work.get() == 0 {
                    return best;
                }
                work.set(work.get() - 1);
                let d = fact.coef(*id);
                if d == 0 || (d > 0) != (*c > 0) {
                    continue;
                }
                // 式子乘 up、关系乘 down，这个变量正好消掉。
                let common = gcd(c.abs(), d.abs());
                let (up, down) = (d.abs() / common, c.abs() / common);
                let (Some(mu), Some(next)) = (state.mu.checked_mul(up), state.form.times(up).and_then(|f| f.plus(fact, -down))) else { continue };
                let mut by = BTreeMap::new();
                let fits = state.by.iter().all(|(i, n)| n.checked_mul(up).map(|n| by.insert(*i, n)).is_some());
                let slot = by.entry(index as u32).or_insert(0);
                let Some(sum) = slot.checked_add(down).filter(|_| fits) else { continue };
                *slot = sum;
                if seen.insert((mu, next.clone())) {
                    queue.push_back(State { mu, form: next, by, depth: state.depth + 1 });
                }
            }
        }
    }
    best
}

fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a.max(1)
}

/// “式子 ≤ 0”写成人看的样子：系数是正的放左边，负的挪到右边。`x - y + 1 ≤ 0` 写成 `x + 1 <= y`。
pub(crate) fn show(terms: &[(&str, i128)], k: i128) -> String {
    let side = |positive: bool| {
        let mut parts: Vec<String> = Vec::new();
        for (name, c) in terms.iter().filter(|(_, c)| (*c > 0) == positive) {
            parts.push(if c.unsigned_abs() == 1 { (*name).to_string() } else { format!("{} * {name}", c.unsigned_abs()) });
        }
        if k != 0 && (k > 0) == positive {
            parts.push(k.unsigned_abs().to_string());
        }
        if parts.is_empty() {
            "0".to_string()
        } else {
            parts.join(" + ")
        }
    };
    format!("{} <= {}", side(true), side(false))
}

/// （挂在第几个表达式上，说的是什么）→（式子的乘数，用到的各条关系和乘数）。
type Table = BTreeMap<(u32, What), (u64, Vec<(u32, u64)>)>;

/// 一遍核对里用到的理由：程序带着的，和（只在找理由的时候）这一遍新找到的。
pub(crate) struct Notes {
    /// 表达式的编号。程序不带理由、也不是在找理由的时候是空的：那样就完全不记关系，和没有这一层一样。
    ids: HashMap<*const Expr, u32>,
    proofs: RefCell<Table>,
    /// 正式那一遍里查过的理由。
    used: RefCell<BTreeSet<(u32, What)>>,
    /// 找过、没找到的地方：同一遍里不再找。
    tried: RefCell<BTreeSet<(u32, What)>>,
    pub seek: bool,
    fresh: RefCell<Vec<Proof>>,
    pub work: Cell<u64>,
}

impl Notes {
    /// 照程序带着的理由核对。理由表不成样子就是 `Err`。
    pub fn given(program: &Program) -> Result<Notes, &'static str> {
        Notes::new(program, false, 0)
    }

    /// 一边核对一边找理由。
    pub fn seeking(program: &Program, work: u64) -> Result<Notes, &'static str> {
        Notes::new(program, true, work)
    }

    fn new(program: &Program, seek: bool, work: u64) -> Result<Notes, &'static str> {
        let ids = if seek || !program.proofs.is_empty() { walk::numbering(program) } else { HashMap::new() };
        if program.proofs.len() > MAX_PROOFS {
            return Err("理由太多了");
        }
        if program.proofs.windows(2).any(|w| (w[0].node, w[0].what) >= (w[1].node, w[1].what)) {
            return Err("理由没有按先后排好，或者同一个地方有两条");
        }
        if program.proofs.iter().any(|p| p.node as usize >= ids.len()) {
            return Err("有一条理由说的地方不在程序里");
        }
        let proofs = program.proofs.iter().map(|p| ((p.node, p.what), (p.mu, p.terms.clone()))).collect();
        Ok(Notes { ids, proofs: RefCell::new(proofs), used: RefCell::default(), tried: RefCell::default(), seek, fresh: RefCell::default(), work: Cell::new(work) })
    }

    /// 要不要记关系。
    pub fn active(&self) -> bool {
        !self.ids.is_empty()
    }

    pub fn id(&self, e: &Expr) -> Option<u32> {
        self.ids.get(&std::ptr::from_ref(e)).copied()
    }

    /// 这个地方挂着的理由。`mark` 是说这是正式的那一遍：记下它被查过。
    pub fn get(&self, node: u32, what: What, mark: bool) -> Option<(u64, Vec<(u32, u64)>)> {
        let found = self.proofs.borrow().get(&(node, what)).cloned();
        if found.is_some() && mark {
            self.used.borrow_mut().insert((node, what));
        }
        found
    }

    /// 这个地方还值不值得找：已经有理由了，或者这一遍找过了，就不找。
    pub fn open(&self, node: u32, what: What) -> bool {
        self.seek && !self.proofs.borrow().contains_key(&(node, what)) && self.tried.borrow_mut().insert((node, what))
    }

    /// 新找到一条。
    pub fn add(&self, node: u32, what: What, found: Found) {
        if self.proofs.borrow().len() < MAX_PROOFS {
            self.proofs.borrow_mut().insert((node, what), (found.mu, found.terms.clone()));
            self.fresh.borrow_mut().push(Proof { node, what, mu: found.mu, terms: found.terms });
        }
    }

    /// 这一遍新找到的。
    pub fn fresh(self) -> Vec<Proof> {
        self.fresh.into_inner()
    }

    /// 带着却没有用上的理由：没有的话就是 `None`。
    pub fn unused(&self) -> Option<(u32, What)> {
        let used = self.used.borrow();
        self.proofs.borrow().keys().find(|key| !used.contains(key)).copied()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn form(terms: &[(LocalId, i128)], k: i128) -> Lin {
        Lin { terms: terms.to_vec(), k }
    }

    #[test]
    fn forms_add_up_term_by_term() {
        let (x, y) = (Lin::var(3), Lin::var(5));
        assert_eq!(x.plus(&y, -1), Some(form(&[(3, 1), (5, -1)], 0)));
        assert_eq!(x.plus(&y, -1).unwrap().plus(&x, -1), Some(form(&[(5, -1)], 0)));
        assert_eq!(y.plus(&x, 2).unwrap().shift(7), Some(form(&[(3, 2), (5, 1)], 7)));
        assert_eq!(x.times(0), Some(Lin::default()));
        // 装不下就是没有，不会绕回来。
        assert_eq!(form(&[(0, i128::MAX)], 0).plus(&Lin::var(0), 1), None);
        assert_eq!(form(&[], i128::MIN).times(-1), None);
        // 项太多也是没有。
        let many = (0..MAX_TERMS as u32).fold(Lin::default(), |sum, id| sum.plus(&Lin::var(id), 1).unwrap());
        assert_eq!(many.terms.len(), MAX_TERMS);
        assert_eq!(many.plus(&Lin::var(99), 1), None);
    }

    #[test]
    fn a_chain_of_comparisons_is_found_and_checks_out() {
        // 已知 x <= y、y <= z、z <= 100；x、y 自己什么范围都不知道。
        let facts = [form(&[(0, 1), (1, -1)], 0), form(&[(1, 1), (2, -1)], 0)];
        let range = |id: LocalId| if id == 2 { (0, 100) } else { (i64::MIN, i64::MAX) };
        let found = search(&Lin::var(0), &facts, &range, &Cell::new(10_000)).unwrap();
        assert_eq!((found.bound, found.mu, found.terms.clone()), (100, 1, vec![(0, 1), (1, 1)]));
        // 照着核对：x − (x − y) − (y − z) = z。
        assert_eq!(combine(&Lin::var(0), &facts, found.mu, &found.terms), Ok(Lin::var(2)));
        // 没有力气就只剩“什么都不用”的那一条，而 x 自己没有范围：找不到。
        assert!(search(&Lin::var(0), &facts, &range, &Cell::new(0)).is_none());
        // 变量自己消掉了的式子，不用哪条关系也有结论。
        let same = search(&form(&[], 8), &facts, &range, &Cell::new(0)).unwrap();
        assert_eq!((same.bound, same.mu, same.terms.len()), (8, 1, 0));
    }

    #[test]
    fn multipliers_are_worked_out_when_coefficients_differ() {
        // 已知 2x <= y、y <= 9：x 不超过 4（9 / 2 往下取整）。
        let facts = [form(&[(0, 2), (1, -1)], 0), form(&[(1, 1)], -9)];
        let range = |_: LocalId| (i64::MIN, i64::MAX);
        let found = search(&Lin::var(0), &facts, &range, &Cell::new(10_000)).unwrap();
        assert_eq!((found.bound, found.mu, found.terms.clone()), (4, 2, vec![(0, 1), (1, 1)]));
        assert_eq!(combine(&Lin::var(0), &facts, 2, &found.terms), Ok(Lin::constant(9)));
    }

    #[test]
    fn a_badly_written_proof_is_an_error() {
        let facts = [form(&[(0, 1)], -5), form(&[(0, 1)], -7)];
        let x = Lin::var(0);
        assert_eq!(combine(&x, &facts, 1, &[(0, 1)]), Ok(Lin::constant(5)));
        assert!(combine(&x, &facts, 0, &[(0, 1)]).is_err());
        assert!(combine(&x, &facts, 1, &[(0, 0)]).is_err());
        assert!(combine(&x, &facts, 1, &[(1, 1), (0, 1)]).is_err());
        assert!(combine(&x, &facts, 1, &[(0, 1), (0, 1)]).is_err());
        assert!(combine(&x, &facts, 1, &[(2, 1)]).is_err());
        assert!(combine(&x, &facts, u64::MAX, &[(0, u64::MAX)]).is_ok());
        assert!(combine(&form(&[(0, i128::MAX / 2)], 0), &facts, 3, &[]).is_err());
    }

    #[test]
    fn relations_read_the_way_they_would_be_written() {
        assert_eq!(show(&[("x", 1), ("y", -1)], 1), "x + 1 <= y");
        assert_eq!(show(&[("x", 1)], -5), "x <= 5");
        assert_eq!(show(&[("x", -1)], 0), "0 <= x");
        assert_eq!(show(&[("a", 2), ("b", -3), ("result", 1)], -4), "2 * a + result <= 3 * b + 4");
    }
}
