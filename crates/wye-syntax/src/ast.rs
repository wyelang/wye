//! 语法树。只记录写了什么，不做任何判断：类型、权限、上界都是后面几层的事。

use crate::span::Span;

#[derive(Clone, Debug, PartialEq)]
pub struct File {
    /// 从别的文件引入的函数，写在文件的最前面。
    pub uses: Vec<Use>,
    /// 文件里自己定义的类型，按写的先后。和函数一样，写在 check 前面还是后面都一样。
    pub types: Vec<TypeDef>,
    /// 文件里自己定义的函数，按写的先后。写在 check 前面还是后面都一样。
    pub funcs: Vec<FnDef>,
    pub check: Check,
}

/// 模块：只放函数和类型的文件，给别的文件引入。文件名去掉 `.wye` 就是模块的名字。
#[derive(Clone, Debug, PartialEq)]
pub struct Module {
    pub name: String,
    pub uses: Vec<Use>,
    pub types: Vec<TypeDef>,
    pub funcs: Vec<FnDef>,
}

/// 程序自己定义的一种数据：`struct 名字 { 成员: 类型, … }` 或者 `enum 名字 { 变体, 变体(类型, …) }`。
/// 只是数据：不带方法，不带类型参数。
#[derive(Clone, Debug, PartialEq)]
pub struct TypeDef {
    pub name: Ident,
    pub kind: TypeDefKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum TypeDefKind {
    /// 几样有名字的成员摆在一起。
    Struct(Vec<FieldDef>),
    /// 几种情况里的一种，每种可以带值（值没有名字，按位置）。
    Enum(Vec<VariantDef>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct FieldDef {
    pub name: Ident,
    pub ty: Type,
}

#[derive(Clone, Debug, PartialEq)]
pub struct VariantDef {
    pub name: Ident,
    pub fields: Vec<Type>,
}

/// 一个文件读出来是这两样里的一样：有 check（或探针）的是程序，只有函数和类型的是模块。
#[derive(Clone, Debug, PartialEq)]
pub enum Parsed {
    Program(File),
    Module(Module),
}

/// `use 模块名::{函数名, 类型名};`：用到哪个函数、哪个类型写哪个，没有“全部引入”，也不能改名。大写开头的是类型。
#[derive(Clone, Debug, PartialEq)]
pub struct Use {
    pub module: Ident,
    pub names: Vec<Ident>,
    pub span: Span,
}

/// 一个函数：`fn 名字(a: Str, n: Int) -> 类型 { … }`。它碰不了系统。
///
/// 不带契约的，花的步数算在调用它的地方。参数上写了 `max`、或者写了 `requires`、`ensures` 的是带契约的函数：
/// 它单独核对一次，调用的地方只看契约。这里只记写了什么；写得对不对是后面几层的事。
#[derive(Clone, Debug, PartialEq)]
pub struct FnDef {
    pub name: Ident,
    /// `fn or<T>(…)` 里尖括号中的类型参数，每个是一个大写字母。没有写就是空的。
    pub generics: Vec<Generic>,
    pub params: Vec<FnParam>,
    pub ret: Type,
    /// `-> Str max 64`：交出来的文字最长多少字节。只有公理能写（函数交出来的文字多长是算出来的）。
    pub ret_max: Option<Max>,
    /// `requires 条件`：对参数的要求。
    pub requires: Option<Expr>,
    /// `ensures 条件`：对交出来的值的承诺，条件里用 `result` 指它。
    pub ensures: Option<Expr>,
    /// `axiom fn …;`：这是一条公理，函数体在程序外面。这时 `body` 是空的。
    pub axiom: Option<Axiom>,
    /// `decreases 参数名`：这个函数会调用自己，这个参数每调用一层都变小。和 `calls` 一起写。
    pub decreases: Option<Ident>,
    /// `calls N else 值`：从外面调用一次，函数体最多走 N 遍；走完了，再调用交出的就是这个值。
    pub calls: Option<Calls>,
    pub body: Block,
    pub span: Span,
}

/// 调用自己的函数头上的 `calls N else 值`。
#[derive(Clone, Debug, PartialEq)]
pub struct Calls {
    pub value: u64,
    /// `calls N` 那一段。
    pub span: Span,
    /// 次数用完以后交出的值。能写什么（只能是写死的值）由类型那一层说。
    pub otherwise: Expr,
}

/// 一个类型参数：`T`，或者带着约束的 `T: Eq`。
#[derive(Clone, Debug, PartialEq)]
pub struct Generic {
    pub name: Ident,
    /// `T: Eq` 里的 `Eq` 在哪里。写了它，这种值在函数里可以用 `==`、`!=` 比；
    /// 调用的地方给的就得是比得了的那几种。约束只有这一种。
    pub eq: Option<Span>,
}

/// 公理后面的 `budget steps N`：调用一次记多少步。这个数是信着的，没有谁核对。
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Axiom {
    pub steps: u64,
    /// `steps N` 那一段。
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct FnParam {
    pub name: Ident,
    /// `nodes: &mut [Node; max 4096]`：这个参数是借来的缓冲区。记的是 `&mut` 在哪里。
    pub lent: Option<Span>,
    pub ty: Type,
    /// `line: Str max 4K`：这个参数里的文字最长多少字节。
    pub max: Option<Max>,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Max {
    pub value: u64,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Ident {
    pub name: String,
    pub span: Span,
}

/// 探针的一个参数：`line: Str max 8K`，最长多少字节必须写；
/// 或者 `out: &mut [Byte; max 1M]`，外面给的、探针往里写的缓冲区。
#[derive(Clone, Debug, PartialEq)]
pub struct Param {
    pub name: Ident,
    /// 文字最长多少字节。缓冲区的这里是 0。
    pub max: u64,
    /// 是缓冲区的话：`&mut` 在哪里，和它的类型。
    pub out: Option<(Span, Type)>,
}

/// 一项检查、一个探针或者一项修复：名字、返回类型、契约、程序体。
#[derive(Clone, Debug, PartialEq)]
pub struct Check {
    /// `probe`：给它文字，还你数据。`check` 没有参数，给出结论。
    pub probe: bool,
    /// `fix`：会动手改东西，给出的是修复的结论。和 `probe` 不会同时是真的。
    pub fix: bool,
    pub params: Vec<Param>,
    pub name: Ident,
    pub ret: Type,
    pub contract: Vec<Clause>,
    pub body: Block,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Clause {
    pub kind: ClauseKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ClauseKind {
    /// 可以读这些文件的内容。
    Reads(Vec<StrLit>),
    /// 可以看这些文件在不在、权限位和大小，看不到内容。
    Stats(Vec<StrLit>),
    /// 会去掉这些文件的“其他用户可写”。只有修复能写。
    Tightens(Vec<StrLit>),
    /// 只有修复能写：会去掉这几个文件的 SUID、SGID 位。
    Demotes(Vec<StrLit>),
    /// 可以看节点采集好的事实：`ports`（监听端口）、`procs`（进程）。
    Sees(Vec<Ident>),
    Budget(Vec<BudgetItem>),
    /// 一定终止，不会崩溃。
    Total,
}

#[derive(Clone, Debug, PartialEq)]
pub struct StrLit {
    pub value: String,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BudgetKind {
    Steps,
    Bytes,
}

#[derive(Clone, Debug, PartialEq)]
pub struct BudgetItem {
    pub kind: BudgetKind,
    pub value: u64,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Type {
    pub kind: TypeKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum TypeKind {
    /// `Finding`、`Option<Str>`、`Result<Text, FsError>`
    Named { name: Ident, args: Vec<Type> },
    Tuple(Vec<Type>),
    /// `[Str; max 8]`：数组，最多这么多个成员。
    Array { item: Box<Type>, max: Max },
}

#[derive(Clone, Debug, PartialEq)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    /// 最后一个不带分号的表达式，是这个块的值。
    pub tail: Option<Box<Expr>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum StmtKind {
    /// `let 模式 = 初值;`，或者带 `else { 跳走 }`。
    Let { mutable: bool, pat: Pat, ty: Option<Type>, init: Expr, else_: Option<Block> },
    For { pat: Pat, iter: Iter, body: Block },
    Assign { target: Ident, op: AssignOp, value: Expr },
    /// `xs[下标] = 值;`：改缓冲区里的一个成员。
    Put { target: Ident, index: Expr, value: Expr },
    Expr(Expr),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Iter {
    /// `for x in 某个能遍历的东西`
    Expr(Expr),
    /// `for i in 下界..上界`
    Range { lo: Expr, hi: Expr },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AssignOp {
    Set,
    Add,
    Sub,
    Mul,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ExprKind {
    Int(u64),
    Str(String),
    Bool(bool),
    /// 变量、变体或函数的名字：`text`、`None`、`Finding::pass`
    Path(Vec<Ident>),
    Unary { op: UnOp, expr: Box<Expr> },
    Binary { op: BinOp, lhs: Box<Expr>, rhs: Box<Expr> },
    /// `fs::read("/etc/x", max: 256K)`
    Call { callee: Vec<Ident>, args: Vec<Arg> },
    /// `text.lines()`
    MethodCall { recv: Box<Expr>, name: Ident, args: Vec<Arg> },
    /// `listener.port`
    Field { recv: Box<Expr>, name: Ident },
    Tuple(Vec<Expr>),
    /// `[a, b, c]`
    Array(Vec<Expr>),
    /// `&mut nodes`：把一个缓冲区借给这一次调用。只出现在调用函数的参数里。
    Lend(Ident),
    /// `parts[2]`
    Index { recv: Box<Expr>, index: Box<Expr> },
    /// `Token { kind: 1, text: word }`：造一个自己定义的 struct 的值，每个成员都要写。
    Record { name: Ident, fields: Vec<FieldInit> },
    Block(Block),
    If { cond: Box<Expr>, then: Block, else_: Option<Box<Expr>> },
    Match { scrutinee: Box<Expr>, arms: Vec<Arm> },
    Return(Option<Box<Expr>>),
    Break,
    Continue,
}

/// `kind: 1`
#[derive(Clone, Debug, PartialEq)]
pub struct FieldInit {
    pub name: Ident,
    pub value: Expr,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Arg {
    /// `max: 256K` 里的 `max`
    pub name: Option<Ident>,
    pub value: Expr,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Arm {
    pub pat: Pat,
    pub guard: Option<Expr>,
    pub body: Expr,
    pub span: Span,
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
pub struct Pat {
    pub kind: PatKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum PatKind {
    /// `_`
    Wild,
    /// 小写开头的名字：绑定一个变量。
    Bind(Ident),
    Int { value: u64, negative: bool },
    Str(String),
    Bool(bool),
    /// 大写开头的名字：匹配一个变体，比如 `Ok(text)`、`None`。
    Variant { path: Vec<Ident>, args: Vec<Pat> },
    Tuple(Vec<Pat>),
    /// `3306 | 5432`
    Or(Vec<Pat>),
    /// `Token { kind: k, text: _ }`：把一个自己定义的 struct 拆开，每个成员都要写。
    Record { name: Ident, fields: Vec<FieldPat> },
}

/// `kind: k`
#[derive(Clone, Debug, PartialEq)]
pub struct FieldPat {
    pub name: Ident,
    pub pat: Pat,
}
