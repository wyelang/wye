//! 核心表示：名字和类型都已经写明的程序。
//!
//! 和语法树的区别：
//! - 变量不再是名字，而是编号（[`LocalId`]），类型记在 [`Program::locals`] 里。同名的变量各有各的编号。
//! - 调用指到标准库里确定的一个函数（[`Func`]）；方法调用也是调用，接收者是第一个参数；带名字的参数按位置排好。
//! - 每个表达式、每个块都带着自己的类型。
//! - `x += 1` 写成 `x = x + 1`。
//!
//! 它保留了源程序的结构（块、if、match、for），没有拆成跳转：
//! 有结构，“每个循环都有上界”才好核对。

use std::sync::Arc;

use crate::stdlib::{self, Field, Func, Variant};
use crate::ty::{Ty, TypeDef};

/// 核心表示的版本。0 是没有自己定义函数的程序，1 是有的，2 是有函数带着契约的，
/// 3 是带着理由的（[`Program::proofs`]），或者函数的契约里写了关系的；4 是用了数组的；都还在变，不保证兼容。
pub const VERSION: u32 = 0;
pub const VERSION_WITH_FUNCS: u32 = 1;
pub const VERSION_WITH_CONTRACTS: u32 = 2;
pub const VERSION_WITH_PROOFS: u32 = 3;
pub const VERSION_WITH_ARRAYS: u32 = 4;
/// 6 是修复：会动手改东西的程序（[`Program::is_fix`]）。格式是版本 4 的样子，契约里多两张表（`tightens`、`demotes`），
/// 多一种类型（回执）。5 是没有回执的那一版修复，不再写、也不再收。
pub const VERSION_WITH_ACTS: u32 = 6;
pub const VERSION_WITHOUT_RECEIPTS: u32 = 5;
/// 7 是关系里算上了可变变量的（[`Program::moving`]）：格式是版本 4 的样子，理由表后面多一张不变式表。
/// 8 是这样的修复：版本 6 的样子，同样多一张不变式表。
pub const VERSION_WITH_MOVING: u32 = 7;
pub const VERSION_WITH_MOVING_ACTS: u32 = 8;
/// 9 是带特性位的检查，10 是带特性位的修复（S22）：版本号后面跟一个字节，每一位说程序用了哪一样新东西；
/// 表的样子同版本 7 / 8（不变式表只在 [`FLAG_MOVING`] 那一位是 1 的时候有）。以后加东西加位，不再加版本。
/// 按字节看文字的程序（[`Program::uses_bytes`]）、自己定义了类型的程序（[`Program::uses_types`]）写成这两个版本；
/// 没用到的照旧是原来的版本，一个字节不差。
pub const VERSION_WITH_FLAGS: u32 = 9;
pub const VERSION_WITH_FLAGS_ACTS: u32 = 10;
/// 特性位：关系里算上了可变变量（[`Program::moving`]）。
pub const FLAG_MOVING: u8 = 1;
/// 特性位：按字节看文字（[`Program::uses_bytes`]）。
pub const FLAG_BYTES: u8 = 2;
/// 特性位：程序自己定义了类型（[`Program::types`]）。这一位是 1 的，特性位后面紧跟着一张类型表。
pub const FLAG_TYPES: u8 = 4;
/// 现在认得的特性位。别的位是 1 的程序包不收。
pub const FLAGS: u8 = FLAG_MOVING | FLAG_BYTES | FLAG_TYPES;

pub type LocalId = u32;

/// 对应源文件里的哪一段（字节偏移）。只用来报错，不是程序的一部分。
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct At {
    pub start: u32,
    pub end: u32,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Program {
    pub name: String,
    /// 名字在源文件里的位置。“契约里少了一项”这种错没有别的地方可指，就指在这里。
    pub at: At,
    /// 探针的参数，都是一段文字，写的是最长多少字节。第 i 个参数就是变量 `$i`。检查没有参数。
    pub params: Vec<u64>,
    /// 探针往几个外面给的缓冲区里写（S26）。它们的变量紧接在文字参数后面，都是可变的数组：进来的时候总是空的，
    /// 探针跑完以后里面有什么，就是交出去的东西。没有结果的那一次，里面的东西不作数。检查和修复没有。
    pub outs: u32,
    /// 交出来的是什么。检查是 `Finding`；探针是一份数据（[`Ty::is_data`]）。
    pub ret: Ty,
    pub contract: Contract,
    /// 程序自己定义的类型（S23）。一个定义只能提到排在它前面的，第 i 个的编号就是 i；每个都要用到。
    /// 程序里别处出现的 [`Ty::Def`] 都得是这张表里的某一个（几丁核对）。大多数程序一个也没有。
    pub types: Vec<Arc<TypeDef>>,
    /// 全部变量。程序体自己的排在最前面，后面是各个函数的，一个函数的挨在一起（见 [`Program::starts`]）。
    /// 变量的编号在整个程序里不重复：核对的时候一个函数只走一遍，用不着给每次调用另开一份。
    /// （调用自己的函数执行起来同一时刻不止一份变量：那是执行的一方的事，见 [`Recur`]。）
    pub locals: Vec<Local>,
    /// 程序自己定义的函数。一个函数只能调用排在它前面的；写了 [`Function::recur`] 的另外还能调用自己。
    /// 所以函数之间绕不成圈，要递归只有“自己调用自己、写明最深几层最多几次”这一种。
    pub funcs: Vec<Function>,
    pub body: Block,
    /// 理由：某个地方的算术为什么不会出错，写成“把前面哪几条已知的关系各乘上多少、加起来”。
    /// 是前端找出来的，不可信：核对的一方照着把系数代进去算一遍，算不出要的结论就拒。
    /// 按（表达式的编号，说的是什么）从小到大排，不重复。大多数程序一条也没有。
    pub proofs: Vec<Proof>,
    /// 关系里算不算可变的变量。不算的时候（不用它就过得了的程序都是），一次式子里只有不可变的 `Int` 变量和数组的长度；
    /// 算的时候，可变的 `Int` 变量也能进关系——到它下一次被赋值为止——循环上也才能挂不变式。
    /// 两种算法记下的关系不一样多，理由里说的“第几条”也就不一样，所以程序要写明自己是哪一种。
    pub moving: bool,
    /// 不变式：挂在循环上的关系，每转一圈的开头都成立。和理由一样是前端找出来的，不可信。
    /// 按（哪个循环，各项，常数）从小到大排，不重复。只有 [`Program::moving`] 的程序能带。
    pub invariants: Vec<Invariant>,
}

/// 程序自己定义的函数：给它数据，还你数据，别的什么都不碰。
#[derive(Clone, Debug, PartialEq)]
pub struct Function {
    /// 源程序里的名字。程序包里不带（和变量的名字一样）。
    pub name: String,
    pub at: At,
    /// 它一共有几个变量（参数也算）。
    pub locals: u32,
    /// 头几个变量是参数。放数组的可变变量当参数，是借来的缓冲区（S26）：东西在调用的一方那里。
    pub params: u32,
    pub ret: Ty,
    /// 它自己的契约。有的话，这个函数单独核对一次，调用的地方只看契约；没有的话，每个调用的地方照着给的参数把函数体走一遍。
    pub contract: Option<FnContract>,
    /// 这是一条公理：函数体在程序外面，这里只有它的契约。`body` 是空的，`locals` 就是参数。
    pub outside: Option<Outside>,
    /// 这个函数会调用自己（S25）：最深几层、最多几次都写在这里。只有写了它的函数，函数体里才能调用自己。
    pub recur: Option<Recur>,
    pub body: Block,
}

/// 调用自己的函数要写明的两样（S25）。两样合起来，它一定会停、最多花多少步也算得出来：
///
/// - **深度**：第 `depth` 个参数是一个只减不增的数。契约里它的范围是 `lo..=hi`（`lo ≥ 0`）；函数体里每一处调用自己，
///   这个位置上给的都是“自己的那个参数减一个正的数字”，而且不小于 `lo`。所以同一时刻最多有 `hi − lo + 1` 层在跑
///   （[`Function::levels`]）：执行的一方要留多少栈，是照它算的。
/// - **次数**：从函数外面调用一次，函数体最多走 `calls` 遍——不管是在哪一层、在不在循环里调用的自己。
///   办法是一个看不见的计数器：从外面调用时拨到 `calls`；每次调用（外面的、自己的）先看它，是 0 就不走函数体、
///   直接交出 `otherwise`，不是 0 就减一再走。最坏的步数就是“函数体走一遍最坏多少”乘上 `calls`。
///
/// 只有探针能用：程序包里装不下它，节点上也就不会有。
#[derive(Clone, Debug, PartialEq)]
pub struct Recur {
    /// 第几个参数是深度。它是 `Int`，契约里写着范围。
    pub depth: u32,
    /// 从外面调用一次，函数体最多走这么多遍。至少是 1。
    pub calls: u64,
    /// 次数用完以后，调用交出来的值。是写死的（[`constant`]），类型就是函数的返回类型。
    pub otherwise: Expr,
}

/// 是不是一个写死的值：数字（前面可以带负号）、布尔、文字，和拿它们拼成的变体、元组、自己定义的类型的值。
/// 里面没有变量、没有调用、没有运算——算它用不着任何别的东西，也不会出错。
pub fn constant(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Str(_) => true,
        ExprKind::Unary(UnOp::Neg, inner) => matches!(inner.kind, ExprKind::Int(n) if n != i64::MIN),
        ExprKind::Make(_, items) | ExprKind::Tuple(items) => items.iter().all(constant),
        _ => false,
    }
}

impl Function {
    /// 调用自己的函数同一时刻最多有几层在跑：深度那个参数的范围里有几个数。
    /// 不是调用自己的函数、或者契约里没有给那个参数写从 0 起的范围，就是 `None`。
    pub fn levels(&self) -> Option<u64> {
        let recur = self.recur.as_ref()?;
        match self.contract.as_ref()?.needs.get(recur.depth as usize)? {
            Need::Within(lo, hi) if *lo >= 0 && lo <= hi => Some((hi - lo) as u64 + 1),
            _ => None,
        }
    }

    /// 深度那个参数的范围（两头都含）。
    pub fn depths(&self) -> Option<(i64, i64)> {
        let recur = self.recur.as_ref()?;
        match self.contract.as_ref()?.needs.get(recur.depth as usize)? {
            Need::Within(lo, hi) if *lo >= 0 && lo <= hi => Some((*lo, *hi)),
            _ => None,
        }
    }
}

/// 公理：程序外面的一个函数。它做什么这里看不到，**没有谁核对过**：
/// 契约里写的（收什么、交什么、保证什么）和这里写的步数都是信着的。
///
/// 所以它只能出现在探针里（探针是编进别的程序里的，外面的代码由那个程序给）；
/// 程序包里装不下它，节点上也就不会有。执行的一方拿到它交出来的值，要照契约再看一眼。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Outside {
    /// 调用一次记这么多步。
    pub steps: u64,
    /// 交出来的值里有文字的话：每一段最长这么多字节。也是信着的，执行的一方每次都量一遍。
    /// 交出来的值里没有文字就是 `None`；有文字就一定写着。
    pub max: Option<u64>,
}

/// 函数的契约：对参数的要求，对交出来的数的保证。
///
/// 类型那一层核对它写得成不成样子；守不守得住——调用的地方给的参数满足要求、函数体交出来的数在保证的范围里——是预算那一层的事。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnContract {
    /// 每个参数一项，和参数一样多。至少有一项不是 [`Need::Any`]，或者有 `ensures`：什么都没说的契约不算契约。
    pub needs: Vec<Need>,
    /// 交出来的数在这个范围里。只有交出 `Int` 的函数能写。
    pub ensures: Option<Promise>,
    /// `requires` 里说参数之间关系的那几条（一个参数和一个数字比大小的不在这里，在 `needs` 里）。
    pub relations: Vec<Rel>,
    /// `ensures` 里说结果和参数之间关系的那几条（结果和一个数字比大小的不在这里，在 `ensures` 里）。
    pub promises: Vec<Rel>,
}

/// 一条关系：`Σ 系数 × 参数 + result × 结果 + constant ≤ 0`。
///
/// `a <= b` 是 `a - b <= 0`；`a < b` 是 `a - b + 1 <= 0`（都是整数）；`a == b` 拆成两条。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rel {
    /// （第几个参数，系数）。按参数的先后排，一个参数只出现一次，系数不是 0。提到的参数都是 `Int`。
    pub terms: Vec<(u32, i64)>,
    /// 结果的系数。`requires` 里是 0；`ensures` 里不是 0。
    pub result: i64,
    pub constant: i64,
    pub at: At,
}

impl FnContract {
    /// 契约里有没有写关系。写了的程序是版本 3。
    pub fn relational(&self) -> bool {
        !self.relations.is_empty() || !self.promises.is_empty()
    }
}

/// 一条理由：为什么某个式子不会超过某个数。
///
/// 已知的关系都是 `L ≤ 0` 的样子（L 是几个不可变的 `Int` 变量乘上系数、加上常数）。理由给出 `mu` 和几个乘数 `λ`：
/// `mu × 式子 − Σ λ × L` 里剩下的变量各取自己范围里最不利的那一头，得到的数除以 `mu`（往下取整），
/// 就是这个式子的上界——因为每个 `L ≤ 0`、每个 `λ > 0`。核对只要做乘法和加法，不用搜索。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    /// 说的是哪个表达式：它在 [`crate::walk::exprs`] 里排第几个。
    pub node: u32,
    pub what: What,
    /// 至少是 1。
    pub mu: u64,
    /// （第几条已知的关系，乘数）。关系从现在这一段代码（函数体或者程序体）开头数起；按编号从小到大排，乘数不是 0。
    /// 编号最高位是 1 的（[`crate::rules::HELD`]）说的是不变式表里的第几条：它现在得正起着作用。
    pub terms: Vec<(u32, u64)>,
}

/// 不变式：循环每转一圈的开头，`Σ 系数 × 变量 + constant ≤ 0` 都成立。
///
/// 变量可以是：这个循环自己的循环变量（只有 `for i in a..b` 有）；进循环时看得见的 `Int` 变量；
/// 放数组的变量（说的是它的长度）。循环里会变的只能是计数器——循环体里给它赋值的地方都是 `x += d`、`x -= d`。
///
/// 核对的一方核对两件事，都只是乘法和加法：
/// - 进循环时成立：循环变量换成开头 `a`，照 `mu`、`by` 把进循环前已知的关系加起来（和 [`Proof`] 一样）。
/// - 转一圈以后还成立：循环变量加了 1，每个计数器这一圈最多加多少、最多减多少都取最不利的，式子没有变大。
///
/// 循环里它一直起作用，到式子里哪个变量被赋值为止。出了循环，没有循环变量的原样成立；
/// 有循环变量的，看得出 `a <= b` 的话，把循环变量换成结尾 `b` 的那一条成立。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Invariant {
    /// 挂在哪个循环上：`for i in a..b` 的 `b`、`for x in 式子` 的那个式子，在 [`crate::walk::exprs`] 里排第几个。
    pub node: u32,
    /// （变量，系数）。按变量编号从小到大排，一个变量只出现一次，系数不是 0；至少有一项。
    pub terms: Vec<(LocalId, i64)>,
    pub constant: i64,
    /// 进循环时为什么成立。至少是 1。
    pub mu: u64,
    /// （第几条已知的关系，乘数），和 [`Proof::terms`] 一样的写法。
    pub by: Vec<(u32, u64)>,
}

/// 一条理由说的是什么。
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum What {
    /// 这个表达式的值不超过多少。
    Upper,
    /// 这个表达式的值不小于多少（也就是它的相反数不超过多少）。
    Lower,
    /// 这个表达式是 `for i in lo..hi` 的 `hi`：`hi - lo` 不超过多少，也就是最多转几圈。
    Span,
    /// 这个表达式是对带契约的函数的调用：这一次给的参数满足它 `requires` 里的第几条关系。
    Requires(u32),
    /// 这个表达式是带契约的函数交出来的值：它满足 `ensures` 里的第几条关系。
    Ensures(u32),
    /// 这个表达式是下标：它比那个数组的长度小（`下标 - 长度 + 1 ≤ 0`）。
    Index,
    /// 这个表达式是 `push` 进缓冲区的那个值：这时候缓冲区还没满（`长度 - 上限 + 1 ≤ 0`）。
    Room,
    /// 这个表达式是 `xs[i] = 值` 的那个值：下标比缓冲区现在的长度小（`下标 - 长度 + 1 ≤ 0`）。
    Place,
    /// 这个表达式是一句赋值的右边：不变式表里的第几条，过了这一句还成立（把里面被赋值的变量换成新的值，还是 ≤ 0）。
    /// 要排在最后：同一个表达式上的这一种理由是连着的一段。
    Kept(u32),
}

/// 对一个参数的要求。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Need {
    /// 没有要求。
    Any,
    /// `Int` 参数在这个范围里，两头都含。不会是整个 `Int`（那就是没有要求）。
    Within(i64, i64),
    /// 参数里的每一段文字最长这么多字节。类型里有文字的参数必须写。
    Max(u64),
    /// 这个参数是借来的缓冲区（S26）：`xs: &mut [T; max N]`。类型就说完了，没有别的要求；
    /// 函数里面只知道它现在有 0 到 N 个成员。收缓冲区的函数总是带着契约的，所以它只单独核对一次。
    Buffer,
}

/// 交出来的数在 `lo` 到 `hi` 之间，两头都含。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Promise {
    pub lo: i64,
    pub hi: i64,
    pub at: At,
}

impl Program {
    /// 各个函数的变量从哪个编号开始。表里的变量个数和各个函数写的对不上，就是 `None`。
    pub fn starts(&self) -> Option<Vec<LocalId>> {
        let total = self.funcs.iter().try_fold(0u32, |sum, f| if f.params <= f.locals { sum.checked_add(f.locals) } else { None })?;
        let mut next = u32::try_from(self.locals.len()).ok()?.checked_sub(total)?;
        Some(self.funcs.iter().map(|f| (next, next += f.locals).0).collect())
    }

    /// 程序里有没有数组：哪个变量、哪个表达式、哪个块的类型里有数组就算。用了的程序是版本 4。
    pub fn uses_arrays(&self) -> bool {
        let mut found = self.locals.iter().any(|l| l.ty.has_array()) || self.funcs.iter().any(|f| f.ret.has_array());
        if !found {
            crate::walk::types(self, &mut |ty| found |= ty.has_array());
        }
        found
    }

    /// 程序有没有按字节看文字（S22）：对一个 `Str` 变量取下标，或者调用了 `Str.len`、`Str.substr`。
    pub fn uses_bytes(&self) -> bool {
        let mut found = false;
        crate::walk::exprs(self, &mut |e| {
            found |= match &e.kind {
                ExprKind::Call(f, _) => f.bytes(),
                ExprKind::Index(id, _) => self.locals.get(*id as usize).is_some_and(|l| l.ty == Ty::Str),
                _ => false,
            }
        });
        found
    }

    /// 外面给的、往里写的缓冲区是哪几个变量。
    pub fn out_ids(&self) -> std::ops::Range<LocalId> {
        let first = u32::try_from(self.params.len()).unwrap_or(u32::MAX);
        first..first.saturating_add(self.outs)
    }

    /// 程序有没有缓冲区（S24）：放数组的可变变量。只有探针能用；程序包里装不下。
    pub fn uses_buffers(&self) -> bool {
        self.locals.iter().any(Local::is_buffer)
    }

    /// 第 `id` 个变量是不是缓冲区。
    pub fn buffer(&self, id: LocalId) -> Option<(&Ty, u32)> {
        match self.locals.get(id as usize) {
            Some(Local { mutable: true, ty: Ty::Array(item, max), .. }) => Some((item, *max)),
            _ => None,
        }
    }

    /// 程序有没有自己定义类型（S23）。
    pub fn uses_types(&self) -> bool {
        !self.types.is_empty()
    }

    /// 程序里有没有调用自己的函数（S25）。只有探针能用；程序包里装不下。
    pub fn uses_recursion(&self) -> bool {
        self.funcs.iter().any(|f| f.recur.is_some())
    }

    /// 带特性位的版本（9、10）里，版本号后面的那个字节。
    pub fn flags(&self) -> u8 {
        (if self.moving { FLAG_MOVING } else { 0 }) | (if self.uses_bytes() { FLAG_BYTES } else { 0 }) | (if self.uses_types() { FLAG_TYPES } else { 0 })
    }

    pub fn version(&self) -> u32 {
        if self.uses_bytes() || self.uses_types() {
            return if self.is_fix() { VERSION_WITH_FLAGS_ACTS } else { VERSION_WITH_FLAGS };
        }
        if self.moving {
            return if self.is_fix() { VERSION_WITH_MOVING_ACTS } else { VERSION_WITH_MOVING };
        }
        if self.is_fix() {
            VERSION_WITH_ACTS
        } else if self.uses_arrays() {
            VERSION_WITH_ARRAYS
        } else if !self.proofs.is_empty() || self.funcs.iter().any(|f| f.contract.as_ref().is_some_and(FnContract::relational)) {
            VERSION_WITH_PROOFS
        } else if self.funcs.iter().any(|f| f.contract.is_some()) {
            VERSION_WITH_CONTRACTS
        } else if self.funcs.is_empty() {
            VERSION
        } else {
            VERSION_WITH_FUNCS
        }
    }

    /// 程序用到的公理：第几个函数，和它。大多数程序一条也没有。
    pub fn axioms(&self) -> impl Iterator<Item = (usize, &Function)> {
        self.funcs.iter().enumerate().filter(|(_, f)| f.outside.is_some())
    }

    /// 探针：给它文字，还你数据，什么都不碰。它只用来生成 Rust、编进别的程序里；程序包里装不下它，所以下发不了。
    pub fn is_probe(&self) -> bool {
        !matches!(self.ret, Ty::Finding | Ty::Outcome)
    }

    /// 修复：会动手改东西的程序。它能做的动作都写在契约里，每一样最多做一次；做之前记下原样，可以撤回。
    /// 只有专门执行修复的入口才给它“手”；当成检查去跑，它什么都改不了。
    pub fn is_fix(&self) -> bool {
        self.ret == Ty::Outcome
    }
}

/// 契约：这项检查声明自己要碰什么、最多花多少。
///
/// 类型检查只是把它照抄下来。程序守不守它，权限那一层（`wye-perms`）核对 `reads`、`stats`、`ports`、`procs`；
/// 预算那一层（`wye-bounds`）核对 `steps`、`bytes`、`total`。
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Contract {
    /// 可以读内容的文件。
    pub reads: Vec<Grant>,
    /// 只能看在不在、权限位是什么的文件。
    pub stats: Vec<Grant>,
    /// 会被收紧权限的文件（去掉“其他用户可写”）。只有修复能写；检查和探针的这一项是空的。
    pub tightens: Vec<Grant>,
    /// 会被去掉 SUID、SGID 位的文件。只有修复能写。
    pub demotes: Vec<Grant>,
    /// 可以看监听端口表。
    pub ports: Option<At>,
    /// 可以看进程表。
    pub procs: Option<At>,
    pub steps: Option<Limit>,
    pub bytes: Option<Limit>,
    pub total: bool,
}

impl Contract {
    /// 契约里写的全部动作：先是 `tightens` 的，再是 `demotes` 的。一次执行里每个最多做一次，
    /// 做了的改动就照这里的先后编号。
    pub fn acts(&self) -> impl Iterator<Item = (stdlib::Need, &Grant)> {
        self.tightens.iter().map(|g| (stdlib::Need::Tighten, g)).chain(self.demotes.iter().map(|g| (stdlib::Need::Demote, g)))
    }
}

/// 契约里的一个路径。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Grant {
    pub path: String,
    pub at: At,
}

/// 契约里的一项预算。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limit {
    pub value: u64,
    pub at: At,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Local {
    pub name: String,
    pub ty: Ty,
    pub mutable: bool,
}

impl Local {
    /// 缓冲区：放在可变变量里的数组。能往里加、能改其中一个；长度会变，所以它只能按下标取、问长度，不能整个拿来当值。
    pub fn is_buffer(&self) -> bool {
        self.mutable && matches!(self.ty, Ty::Array(..))
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub tail: Option<Box<Expr>>,
    /// 块的值的类型；里面有一句一定会离开的话就是 `Never`。
    pub ty: Ty,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Stmt {
    /// 没有 `else_` 时模式一定对得上；有的话 `else_` 一定会离开。
    Let { pat: Pat, init: Expr, else_: Option<Block> },
    For { pat: Pat, iter: Iter, body: Block, at: At },
    Assign { local: LocalId, value: Expr },
    /// `xs.push(值);`：往缓冲区的末尾加一个。`local` 是可变的数组变量；核对的时候要看得出它还没满。
    Push { local: LocalId, value: Expr },
    /// `xs[下标] = 值;`：改缓冲区里已有的一个。下标要比它现在的长度小。
    Put { local: LocalId, index: Expr, value: Expr },
    /// 类型是 `Unit` 或 `Never`：别的值不能丢。
    Expr(Expr),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Iter {
    Range(Expr, Expr),
    Each(Expr),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Expr {
    pub ty: Ty,
    pub kind: ExprKind,
    pub at: At,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ExprKind {
    Int(i64),
    Str(String),
    Bool(bool),
    Local(LocalId),
    Call(Func, Vec<Expr>),
    /// 调用程序自己定义的第几个函数。
    Invoke(u32, Vec<Expr>),
    /// 把一个缓冲区借给这一次调用（S26）：`add(&mut nodes, …)`。只能是 `Invoke` 的参数，不是一个值；
    /// 同一次调用里一个缓冲区只能借一次。类型是缓冲区的类型。调用回来，它只会变长：函数能往里加、能改成员，不能拿走。
    Lend(LocalId),
    /// 造一个变体的值：`Some(x)`、`None`、`FsError::NotFound`。
    Make(Variant, Vec<Expr>),
    Field(Box<Expr>, Field),
    /// 数组：`[a, b, c]`。至少一个成员，成员是同一种数据。
    Array(Vec<Expr>),
    /// 按下标取数组里的一个：`parts[i]`。数组只能是一个变量（放数组的变量都不可变）。
    /// 下标在不在范围里不是运行时碰运气：预算那一层核对 `0 ≤ 下标 < 长度`。
    Index(LocalId, Box<Expr>),
    Unary(UnOp, Box<Expr>),
    Binary(BinOp, Box<Expr>, Box<Expr>),
    /// 空的是 `()`。
    Tuple(Vec<Expr>),
    Block(Block),
    If(Box<Expr>, Block, Option<Box<Expr>>),
    /// 不带条件的那几支合起来一定把每种情况都写到了。
    Match(Box<Expr>, Vec<Arm>),
    Return(Box<Expr>),
    Break,
    Continue,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Arm {
    pub pat: Pat,
    pub guard: Option<Expr>,
    pub body: Expr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    Not,
    Neg,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Or,
    And,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    BitOr,
    BitAnd,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

impl BinOp {
    pub const ALL: [BinOp; 15] = [BinOp::Or, BinOp::And, BinOp::Eq, BinOp::Ne, BinOp::Lt, BinOp::Le, BinOp::Gt, BinOp::Ge, BinOp::BitOr, BinOp::BitAnd, BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::Div, BinOp::Rem];

    pub fn symbol(self) -> &'static str {
        match self {
            BinOp::Or => "||",
            BinOp::And => "&&",
            BinOp::Eq => "==",
            BinOp::Ne => "!=",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::BitOr => "|",
            BinOp::BitAnd => "&",
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Rem => "%",
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Pat {
    Wild,
    Bind(LocalId),
    Int(i64),
    Str(String),
    Bool(bool),
    Variant(Variant, Vec<Pat>),
    /// 空的对上 `()`。
    Tuple(Vec<Pat>),
    /// 多选一。里面不取变量。
    Or(Vec<Pat>),
}
