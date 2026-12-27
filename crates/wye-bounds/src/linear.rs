//! 一次式子、已知的关系、理由。
//!
//! 范围只会一个变量一个变量地说：`lo` 在 0 到 100 之间，`hi` 在 0 到 100 之间。它说不出 `lo <= hi`，
//! 所以 `hi - lo` 在它眼里可能是负的。这里补上变量之间的关系：程序里每写一次比较、每个 `let`、每个 `for`，
//! 都留下一条“某个一次式子 ≤ 0”。要用的时候，把几条已知的关系各乘上一个正数加起来，变量消掉了，剩下的就是要的结论。
//!
//! 找“各乘上多少”是搜索（[`search`]），搜出来的东西不可信；核对只是乘法和加法（[`combine`]），前端和几丁各做一遍。
//! 几丁那一份是另写的，两边共用的只有核心表示里 [`wye_core::ir::Proof`] 的格式和表达式的编号。
//!
//! 可变的整数变量本来不进关系。只看范围和不可变变量过不了的程序，再试一次“算上可变的变量”（`Program::moving`）：
//! 提到它的关系到它下一次被赋值为止。要把一条关系带进循环，得有不变式（[`wye_core::ir::Invariant`]）——
//! 也是这里找（`bounds.rs` 的 `propose`）、两边核对：进循环时成立，转一圈以后还成立。
//!
//! 缓冲区（S24，放在可变变量里的数组）：在式子里它代表“现在有几个成员”，是一个只会变大的数。用了缓冲区的程序
//! 总是算上可变的变量。

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use wye_core::ir::{BinOp, Expr, ExprKind, Invariant, LocalId, Program, Proof, UnOp, What};
use wye_core::rules::{HELD, MAX_INVARIANTS, MAX_PROOFS, MAX_TERMS};
use wye_core::stdlib::Func;
use wye_core::ty::Ty;
use wye_core::walk;

/// 一次式子：几个变量各乘上系数，加上一个常数。变量只能是 `Int` 变量（可变的只在 `Program::moving` 的程序里算），
/// 或者放着数组的变量——那说的是数组的长度（缓冲区的话，是它现在的长度），或者放着文字的不可变变量——那说的是它有多少字节。
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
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

/// 这个表达式写成一次式子。只认数字、`Int` 变量、数组变量和不可变的文字变量的 `.len()`、取负、加、减、乘一个数字；别的都是 `None`。
/// 可变的变量只在程序写明关系里算上它们的时候才认。
/// 只看式子的样子，不看变量现在的范围：同一个式子，走到哪里读出来都一样。
pub(crate) fn lin(program: &Program, e: &Expr) -> Option<Lin> {
    if e.ty != Ty::Int {
        return None;
    }
    match &e.kind {
        ExprKind::Int(v) => Some(Lin::constant(i128::from(*v))),
        ExprKind::Local(id) => program.locals.get(*id as usize).filter(|l| l.ty == Ty::Int && (!l.mutable || program.moving)).map(|_| Lin::var(*id)),
        // 数组造出来就不变，放它的变量也不可变：它的长度和一个不可变的整数一样，走到哪里都是同一个数。
        // 缓冲区（可变的变量里的数组）的长度会变：和可变的整数一样，只在算上可变变量的程序里认。
        ExprKind::Call(Func::ArrayLen, args) => match args.as_slice() {
            [Expr { kind: ExprKind::Local(id), .. }] => program.locals.get(*id as usize).filter(|l| matches!(l.ty, Ty::Array(..)) && (!l.mutable || program.moving)).map(|_| Lin::var(*id)),
            _ => None,
        },
        // 文字也一样：不可变的变量里的那段文字，有多少字节走到哪里都是同一个数。可变的变量不算。
        ExprKind::Call(Func::StrLen, args) => match args.as_slice() {
            [Expr { kind: ExprKind::Local(id), .. }] => program.locals.get(*id as usize).filter(|l| !l.mutable && l.ty == Ty::Str).map(|_| Lin::var(*id)),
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
/// `facts` 按理由里的编号给出那条关系：走到这里记下的、还算数的，或者正起着作用的不变式。
pub(crate) fn combine<'f>(form: &Lin, facts: &dyn Fn(u32) -> Option<&'f Lin>, mu: u64, terms: &[(u32, u64)]) -> Result<Lin, &'static str> {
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
        let fact = facts(*index).ok_or("它用到的那条关系，走到这里还不知道")?;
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
pub(crate) const NEAR: usize = 256;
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

/// 一个变量在循环的一圈里最多减多少（不大于 0）、最多加多少（不小于 0）。
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Drift {
    pub down: i128,
    pub up: i128,
    /// 有几处不是 `x += d`、`x -= d` 的赋值：那样的变成多少都有可能。
    pub wild: u64,
}

impl Drift {
    /// 再记一处赋值：累加的是加上 `lo` 到 `hi` 之间的数、在这一圈里最多执行 `times` 次；不是累加就是 `None`。
    pub fn more(&mut self, by: Option<(i128, i128)>, times: i128) {
        match by {
            Some((lo, hi)) => {
                self.down = self.down.saturating_add(lo.min(0).saturating_mul(times));
                self.up = self.up.saturating_add(hi.max(0).saturating_mul(times));
            }
            None => self.wild = self.wild.saturating_add(1),
        }
    }

    /// 去掉 `spared` 那一部分以后，系数是 `c` 的一项转一圈最多变大多少。说不出来（还有直接赋值的，或者数太大）是 `None`。
    pub fn worst(&self, spared: Drift, c: i128) -> Option<i128> {
        // 顶到头的数已经不准了，不能拿来减。
        if self.down == i128::MIN || self.up == i128::MAX || self.wild == u64::MAX || self.wild > spared.wild {
            return None;
        }
        let (down, up) = (self.down.checked_sub(spared.down)?, self.up.checked_sub(spared.up)?);
        (down <= 0 && up >= 0).then(|| Some(c.checked_mul(down)?.max(c.checked_mul(up)?)))?
    }

    fn hull(self, o: Drift) -> Drift {
        Drift { down: self.down.min(o.down), up: self.up.max(o.up), wild: self.wild.max(o.wild) }
    }
}

/// 一条不变式：挂在哪个循环上（`for i in a..b` 的 `b`、`for x in 式子` 的那个式子是第几个表达式），说的是什么，
/// 进循环的时候凭什么成立。
#[derive(Clone)]
pub(crate) struct Inv {
    pub node: u32,
    pub form: Lin,
    pub mu: u64,
    pub by: Vec<(u32, u64)>,
}

/// 预跑量到的：哪一遍量的，各个变量一圈最多变多少。
type Measured = (u64, BTreeMap<LocalId, Drift>);

/// （挂在第几个表达式上，说的是什么）→（式子的乘数，用到的各条关系和乘数）。
type Table = BTreeMap<(u32, What), (u64, Vec<(u32, u64)>)>;

/// 找不变式时试过、转一圈守不住的：挂在哪个循环上，说的是什么。下一趟不再试。
pub(crate) type Banned = BTreeSet<(u32, Lin)>;

/// 找不变式时想试的：走循环体的时候看到“过了这一句赋值，这条关系成立”，下一趟拿它到那个循环上试。
pub(crate) type Wants = BTreeSet<(u32, Lin)>;

/// 一个循环上最多想试这么多条。
const WANTS: usize = 16;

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
    /// 不变式。前 `given` 条是程序带着的，理由里说的“第几条不变式”就是这里的第几条；
    /// 后面是这一趟试着提出来的，有理由用到了才留下。
    invs: RefCell<Vec<Inv>>,
    given: usize,
    /// （挂在哪里，说的是什么）是第几条。
    index: RefCell<HashMap<(u32, Lin), u32>>,
    /// 正式那一遍里被理由用到过的不变式。
    cited: RefCell<BTreeSet<u32>>,
    /// 试着提出来、结果转一圈守不住的。
    spoiled: RefCell<BTreeSet<u32>>,
    banned: Banned,
    /// 前几趟想试的不变式，和这一趟新想到的。
    wants: Wants,
    more: RefCell<Wants>,
    /// 预跑时量到的：每个循环（按挂不变式的那个表达式的编号）里，各个变量一圈最多变多少。
    /// 前面的数是哪一遍量的：同一遍里走到几次就合起来，换了一遍就重新量。
    drifts: RefCell<HashMap<u32, Measured>>,
    stamps: Cell<u64>,
}

impl Notes {
    /// 照程序带着的理由核对。理由表不成样子就是 `Err`。
    pub fn given(program: &Program) -> Result<Notes, &'static str> {
        Notes::new(program, false, 0, Banned::new(), Wants::new())
    }

    /// 一边核对一边找理由。`banned` 是前几趟试过、不成的不变式，`wants` 是前几趟想到、该试一试的。
    pub fn seeking(program: &Program, work: u64, banned: &Banned, wants: &Wants) -> Result<Notes, &'static str> {
        Notes::new(program, true, work, banned.clone(), wants.clone())
    }

    fn new(program: &Program, seek: bool, work: u64, banned: Banned, wants: Wants) -> Result<Notes, &'static str> {
        let ids = if seek || !program.proofs.is_empty() || !program.invariants.is_empty() { walk::numbering(program) } else { HashMap::new() };
        if program.proofs.len() > MAX_PROOFS {
            return Err("理由太多了");
        }
        if program.proofs.windows(2).any(|w| (w[0].node, w[0].what) >= (w[1].node, w[1].what)) {
            return Err("理由没有按先后排好，或者同一个地方有两条");
        }
        if program.proofs.iter().any(|p| p.node as usize >= ids.len()) {
            return Err("有一条理由说的地方不在程序里");
        }
        if program.proofs.iter().any(|p| matches!(p.what, What::Kept(k) if k as usize >= program.invariants.len())) {
            return Err("有一条理由说的不变式不在表里");
        }
        if !program.moving && !program.invariants.is_empty() {
            return Err("关系里不算可变变量的程序，不能带不变式");
        }
        // 缓冲区的长度是个会变的数：用了它的程序只有算上可变变量的那一种写法。
        let buffers = program.uses_buffers();
        if buffers && !program.moving {
            return Err("用了缓冲区的程序，关系里要算上可变的变量");
        }
        // 不带理由的话，算不算可变变量没有两样：那样的程序只有不算的那一种写法。（正在找的时候还没有，不算错。）
        if program.moving && program.proofs.is_empty() && !seek && !buffers {
            return Err("关系里算上了可变的变量，却一条理由也没有带");
        }
        if program.invariants.len() > MAX_INVARIANTS {
            return Err("不变式太多了");
        }
        if program.invariants.windows(2).any(|w| (w[0].node, &w[0].terms, w[0].constant) >= (w[1].node, &w[1].terms, w[1].constant)) {
            return Err("不变式没有按先后排好，或者有两条一样的");
        }
        for inv in &program.invariants {
            if inv.node as usize >= ids.len() {
                return Err("有一条不变式挂的地方不在程序里");
            }
            // 各项按变量排、不重复、系数不是 0；说的只能是整数变量，放数组的变量（它的长度；可变的就是缓冲区），或者放文字的不可变变量（它的字节数）。
            let sorted = inv.terms.windows(2).all(|w| w[0].0 < w[1].0);
            let numbers = inv.terms.iter().all(|(id, c)| *c != 0 && program.locals.get(*id as usize).is_some_and(|l| l.ty == Ty::Int || matches!(l.ty, Ty::Array(..)) || (!l.mutable && l.ty == Ty::Str)));
            if inv.terms.is_empty() || inv.terms.len() > MAX_TERMS || !sorted || !numbers {
                return Err("有一条不变式写得不成样子");
            }
        }
        let proofs = program.proofs.iter().map(|p| ((p.node, p.what), (p.mu, p.terms.clone()))).collect();
        let invs: Vec<Inv> = program.invariants.iter().map(|inv| Inv { node: inv.node, form: Lin { terms: inv.terms.iter().map(|(id, c)| (*id, i128::from(*c))).collect(), k: i128::from(inv.constant) }, mu: inv.mu, by: inv.by.clone() }).collect();
        let index = (0..).zip(&invs).map(|(k, inv)| ((inv.node, inv.form.clone()), k)).collect();
        Ok(Notes {
            ids,
            proofs: RefCell::new(proofs),
            used: RefCell::default(),
            tried: RefCell::default(),
            seek,
            fresh: RefCell::default(),
            work: Cell::new(work),
            given: invs.len(),
            invs: RefCell::new(invs),
            index: RefCell::new(index),
            cited: RefCell::default(),
            spoiled: RefCell::default(),
            banned,
            wants,
            more: RefCell::default(),
            drifts: RefCell::default(),
            stamps: Cell::new(0),
        })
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

    /// 这个表达式（一句赋值的右边）上挂着的理由，说的是哪几条不变式过了这一句还成立。
    pub fn kept_on(&self, node: u32) -> Vec<u32> {
        let proofs = self.proofs.borrow();
        proofs.range((node, What::Kept(0))..=(node, What::Kept(u32::MAX))).filter_map(|((_, what), _)| if let What::Kept(k) = what { Some(*k) } else { None }).collect()
    }

    /// 新找到一条。
    pub fn add(&self, node: u32, what: What, found: Found) {
        if self.proofs.borrow().len() < MAX_PROOFS {
            self.proofs.borrow_mut().insert((node, what), (found.mu, found.terms.clone()));
            self.fresh.borrow_mut().push(Proof { node, what, mu: found.mu, terms: found.terms });
        }
    }

    /// 带着却没有用上的理由：没有的话就是 `None`。
    pub fn unused(&self) -> Option<(u32, What)> {
        let used = self.used.borrow();
        self.proofs.borrow().keys().find(|key| !used.contains(key)).copied()
    }

    /// 程序带着的不变式里，有没有哪条没被理由用到。
    pub fn idle(&self) -> bool {
        let cited = self.cited.borrow();
        (0..self.given as u32).any(|k| !cited.contains(&k))
    }

    /// 程序带着的、挂在这个循环上的不变式是哪几条。
    pub fn held_on(&self, node: u32) -> std::ops::Range<u32> {
        let invs = self.invs.borrow();
        let given = &invs[..self.given];
        (given.partition_point(|inv| inv.node < node) as u32)..(given.partition_point(|inv| inv.node <= node) as u32)
    }

    pub fn invariant(&self, k: u32) -> Option<Inv> {
        self.invs.borrow().get(k as usize).cloned()
    }

    /// 是不是这一趟试着提出来的（不是程序带着的）。
    pub fn tentative(&self, k: u32) -> bool {
        k as usize >= self.given
    }

    /// 正式的那一遍里，一条理由用上了这几条关系：里面的不变式记一笔。
    pub fn cite(&self, terms: &[(u32, u64)]) {
        let mut cited = self.cited.borrow_mut();
        cited.extend(terms.iter().filter(|(tag, _)| tag & HELD != 0).map(|(tag, _)| tag & !HELD));
    }

    /// 试着提出一条不变式：挂在 `node` 上，说 `form ≤ 0`，进循环时凭的是 `by` 里那几条关系（式子乘 `mu`）。
    /// 给出它是第几条；试过不成的、程序已经带着的、太多了，就是 `None`。
    pub fn propose(&self, node: u32, form: &Lin, mu: u64, by: Vec<(u32, u64)>) -> Option<u32> {
        let key = (node, form.clone());
        if self.banned.contains(&key) {
            return None;
        }
        if let Some(k) = self.index.borrow().get(&key) {
            return Some(*k).filter(|k| self.tentative(*k) && !self.spoiled.borrow().contains(k));
        }
        let mut invs = self.invs.borrow_mut();
        if invs.len() >= MAX_INVARIANTS {
            return None;
        }
        let k = invs.len() as u32;
        invs.push(Inv { node, form: form.clone(), mu, by });
        self.index.borrow_mut().insert(key, k);
        Some(k)
    }

    /// 下一趟想在 `node` 这个循环上试 `form ≤ 0`。
    pub fn want(&self, node: u32, form: &Lin) {
        let key = (node, form.clone());
        if self.seek && !self.banned.contains(&key) && !self.wants.contains(&key) {
            let mut more = self.more.borrow_mut();
            let on = |set: &Wants| set.range((node, Lin::constant(i128::MIN))..).take_while(|(n, _)| *n == node).count();
            if on(&self.wants) + on(&more) < WANTS {
                more.insert(key);
            }
        }
    }

    /// 前几趟想在这个循环上试的。
    pub fn wanted_on(&self, node: u32) -> Vec<Lin> {
        self.wants.iter().filter(|(n, _)| *n == node).map(|(_, form)| form.clone()).collect()
    }

    /// 试着提出来的这一条，转一圈守不住。
    pub fn spoil(&self, k: u32) {
        self.spoiled.borrow_mut().insert(k);
    }

    /// 新的一遍：给它一个号。
    pub fn stamp(&self) -> u64 {
        self.stamps.set(self.stamps.get() + 1);
        self.stamps.get()
    }

    /// 预跑的第 `stamp` 遍里，挂在 `node` 上的循环转一圈，各个变量最多变了这么多。
    pub fn drifted(&self, node: u32, stamp: u64, moved: &BTreeMap<LocalId, Drift>) {
        let mut drifts = self.drifts.borrow_mut();
        let slot = drifts.entry(node).or_insert_with(|| (stamp, BTreeMap::new()));
        if slot.0 != stamp {
            *slot = (stamp, BTreeMap::new());
        }
        for (id, drift) in moved {
            let old = slot.1.entry(*id).or_default();
            *old = old.hull(*drift);
        }
    }

    /// 最近一遍预跑量到的。
    pub fn drift(&self, node: u32) -> Option<BTreeMap<LocalId, Drift>> {
        self.drifts.borrow().get(&node).map(|(_, moved)| moved.clone())
    }

    /// 这一趟走完：新找到的理由、它们用到的新不变式，记进程序里。给出这一趟有没有进展（下一趟还值不值得走）。
    ///
    /// 试着提出来的不变式里，转一圈守不住的不要，并且记进 `banned`，下一趟不再提。靠着它们的也不要——
    /// 进循环时靠它们的、过哪一句赋值时靠它们的不变式，和用到这些的理由；这些不禁，下一趟没有了那几条再重新找。
    /// 留下的不变式排进表里以后，理由里说的“第几条不变式”跟着改。
    pub fn harvest(self, program: &mut Program, banned: &mut Banned, wants: &mut Wants) -> bool {
        let (mut fresh, invs, spoiled, given) = (self.fresh.into_inner(), self.invs.into_inner(), self.spoiled.into_inner(), self.given);
        let thought = wants.len();
        wants.extend(self.more.into_inner());
        let thought = wants.len() > thought;
        // 说“第 k 条不变式过了这一句还成立”的理由，说的是新提的第几条。
        let about = |proof: &Proof| match proof.what {
            What::Kept(k) if k as usize >= given => Some(k),
            _ => None,
        };
        let held = |terms: &[(u32, u64)]| -> Vec<u32> { terms.iter().filter(|(tag, _)| tag & HELD != 0).map(|(tag, _)| tag & !HELD).collect() };
        let before = banned.len();
        banned.extend(spoiled.iter().filter_map(|k| invs.get(*k as usize)).map(|inv| (inv.node, inv.form.clone())));
        // 守不住的，和靠着它们的：进循环时靠的；过某一句赋值时靠的（那一句没算进“转一圈变了多少”，少了这条理由就得重算）。
        let mut gone = spoiled;
        loop {
            let leans = |k: &u32| held(&invs[*k as usize].by).iter().any(|j| gone.contains(j)) || fresh.iter().any(|proof| about(proof) == Some(*k) && held(&proof.terms).iter().any(|j| gone.contains(j)));
            let more: Vec<u32> = (given as u32..invs.len() as u32).filter(|k| !gone.contains(k) && leans(k)).collect();
            if more.is_empty() {
                break;
            }
            gone.extend(more);
        }
        fresh.retain(|proof| !held(&proof.terms).iter().any(|k| gone.contains(k)) && !about(proof).is_some_and(|k| gone.contains(&k)));
        // 留下的新理由用到的新不变式，和这些不变式进循环时、过赋值时靠着的。“它自己过了赋值还成立”不算用到了它。
        let mut wanted: BTreeSet<u32> = BTreeSet::new();
        let mut todo: Vec<u32> = fresh.iter().filter(|proof| about(proof).is_none()).flat_map(|proof| held(&proof.terms)).collect();
        while let Some(k) = todo.pop() {
            if k as usize >= given && wanted.insert(k) {
                todo.extend(invs.get(k as usize).map_or(Vec::new(), |inv| held(&inv.by)));
                todo.extend(fresh.iter().filter(|proof| about(proof) == Some(k)).flat_map(|proof| held(&proof.terms)));
            }
        }
        fresh.retain(|proof| about(proof).is_none_or(|k| wanted.contains(&k)));
        let progress = !fresh.is_empty() || banned.len() > before || thought;
        if fresh.is_empty() {
            return progress;
        }
        program.proofs.extend(fresh);
        if !wanted.is_empty() {
            // 表按（挂在哪里，各项，常数）排。原来的第几条、新提出来的第几条，各自排到了第几。
            let mut all: Vec<(u32, Invariant)> = (0..).zip(std::mem::take(&mut program.invariants)).collect();
            for k in wanted {
                let Some(inv) = invs.get(k as usize) else { continue };
                // 提出来的时候核对过：每个数都装得进 64 位。
                let terms = inv.form.terms.iter().map(|(id, c)| (*id, *c as i64)).collect();
                all.push((k, Invariant { node: inv.node, terms, constant: inv.form.k as i64, mu: inv.mu, by: inv.by.clone() }));
            }
            all.sort_by(|(_, a), (_, b)| (a.node, &a.terms, a.constant).cmp(&(b.node, &b.terms, b.constant)));
            let now: HashMap<u32, u32> = all.iter().zip(0..).map(|((old, _), new)| (*old, new)).collect();
            let renumber = |terms: &mut Vec<(u32, u64)>| {
                for (tag, _) in terms.iter_mut().filter(|(tag, _)| tag & HELD != 0) {
                    *tag = HELD | now.get(&(*tag & !HELD)).copied().unwrap_or(*tag & !HELD);
                }
                terms.sort_by_key(|(tag, _)| *tag);
            };
            for proof in &mut program.proofs {
                renumber(&mut proof.terms);
                if let What::Kept(k) = &mut proof.what {
                    *k = now.get(k).copied().unwrap_or(*k);
                }
            }
            program.invariants = all.into_iter().map(|(_, inv)| inv).collect();
            program.invariants.iter_mut().for_each(|inv| renumber(&mut inv.by));
        }
        program.proofs.sort_by_key(|p| (p.node, p.what));
        progress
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
        assert_eq!(combine(&Lin::var(0), &|i| facts.get(i as usize), found.mu, &found.terms), Ok(Lin::var(2)));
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
        assert_eq!(combine(&Lin::var(0), &|i| facts.get(i as usize), 2, &found.terms), Ok(Lin::constant(9)));
    }

    #[test]
    fn a_badly_written_proof_is_an_error() {
        let facts = [form(&[(0, 1)], -5), form(&[(0, 1)], -7)];
        let x = Lin::var(0);
        let facts = |i: u32| facts.get(i as usize);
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
