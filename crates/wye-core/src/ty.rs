//! 类型。语言自带的是一个封闭的集合；程序另外可以自己定义数据类型（[`TypeDef`]，S23）：
//! 几样有名字的成员摆在一起的（struct），或者几种情况里的一种、每种可以带值的（enum）。
//!
//! 除了两种，都是“纯数据”：可以随便复制，用几次都行。
//!
//! 那两种是回执（[`Ty::Change`]）和修复的结论（[`Ty::Outcome`]）：修复每做一处改动拿到一份回执，
//! 回执在每条路上都要**恰好交代一次**——交给结论（改动留下，或者改回去），或者并进另一份回执；
//! 不能丢、不能用两次。结论里装着回执，所以它也一样：算出来就得交出去。见 [`Ty::once`]。

use std::fmt;
use std::sync::Arc;

/// 元组最多这么多个成员。
pub const MAX_TUPLE: usize = 8;

/// 一个程序最多自己定义这么多种类型。
pub const MAX_TYPES: usize = 32;
/// 自己定义的类型最多这么多种情况（struct 算一种）。
pub const MAX_VARIANTS: usize = 64;
/// 每种情况最多带这么多个成员。
pub const MAX_FIELDS: usize = 16;

/// 一个类型最多由这么多个部分组成（`Option<(Str, Int)>` 是 4 个），最多套这么多层。
///
/// 不设上限的话，`let b = (a, a, a, a, a, a, a, a);` 每写一行类型就大八倍，十行就能把检查器的内存吃光。
/// 层数的上限和语法的嵌套上限一样：所有顺着类型往里走的递归，深度都不会超过语法那边已经量过的深度。
pub const MAX_TY_NODES: usize = 256;
pub const MAX_TY_DEPTH: usize = 64;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ty {
    /// 64 位有符号整数。只有这一种整数。
    Int,
    Bool,
    /// 一段文字。它是读进来的内容里的一段，活到这项检查结束。
    Str,
    /// `()`：没有值。
    Unit,
    /// `return`、`break`、`continue` 的类型：走到这里就离开了，不会留下值。
    Never,
    /// 检查的结论。
    Finding,
    /// 修复的结论：做了、不用做、没做成。它带着交给它的回执，所以也要恰好用一次。
    Outcome,
    /// 回执：修复做了的一处改动（可以是并在一起的几处）。只有动手的函数交得出来，只有修复的程序体里有。
    Change,
    /// 读文件、看文件属性时可能出的错。
    FsError,
    /// 监听端口表里的一项。
    Listener,
    /// 进程表里的一项。
    Proc,
    /// 一个字节（S26）。它不是一种值，只能当缓冲区的成员：`out: &mut [Byte; max 1M]`。
    /// 放进去的是 0 到 255 的 `Int`，取出来还是 `Int`；一个成员占一个字节，不是八个。见 [`Ty::member`]。
    Byte,
    Option(Box<Ty>),
    Result(Box<Ty>, Box<Ty>),
    /// 一串值，只能用 `for` 遍历或者用 `.nth()` 取其中一个。
    Seq(Box<Ty>),
    /// 数组：收好了的一串值，最多这么多个。可以按下标取、问有几个、用 `for` 遍历。源程序里写成 `[Str; max 8]`。
    Array(Box<Ty>, u32),
    /// 两个以上成员的元组。
    Tuple(Vec<Ty>),
    /// 泛型函数的类型参数，一个大写字母：`fn or<T>(…)` 里的 `T`。
    ///
    /// 只在写程序的一侧、查泛型函数的定义时出现：它代表“某一种数据，不知道是哪一种”，所以什么运算都做不了，
    /// 只能原样传来传去。调用的地方按用到的类型各出一份函数，那里面已经没有它。
    /// 核心表示、程序包、几丁、解释器里都没有它：程序包写不出它，几丁见到就拒。
    Param(u8),
    /// 程序自己定义的类型。定义就带在里面：它只能提到排在它前面的定义，所以不会自己套自己；
    /// 展开以后的大小在造它的时候就卡过（[`TypeDef::new`]），顺着它往里走的递归和走别的类型一样有底。
    Def(Arc<TypeDef>),
}

/// 程序自己定义的一种数据：一种或者几种情况，每种情况带着几个成员。只有一种情况的就是 struct，成员可以按位置取出来。
///
/// 只能用 [`TypeDef::new`] 造，所以凡是造得出来的都守着这几条：成员都是数据（没有数组）；提到的别的定义都排在它前面；
/// 连同提到的定义一起展开，不超过 [`MAX_TY_NODES`] 个部分、[`MAX_TY_DEPTH`] 层。
///
/// 名字（类型的、各种情况的、成员的）只给人看：程序包里不带，两个定义是不是同一个也不看名字，看的是编号和各个成员的类型。
#[derive(Clone, Debug)]
pub struct TypeDef {
    id: u32,
    name: String,
    record: bool,
    variants: Vec<VariantDef>,
    nodes: usize,
    depth: usize,
    text: bool,
}

/// 自己定义的类型的一种情况。
#[derive(Clone, Debug)]
pub struct VariantDef {
    /// 源程序里的名字。程序包里不带。
    pub name: String,
    pub fields: Vec<Ty>,
    /// 各个成员的名字：struct 才有，和成员一样多；enum 的成员没有名字，这里是空的。
    pub names: Vec<String>,
}

/// 一个定义为什么不成样子。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DefError {
    /// 一种情况都没有；或者只有一种情况，它又不带成员。
    Empty,
    /// 情况太多。
    Variants,
    /// 第几种情况的成员太多，或者成员的名字和成员不一样多。
    Fields(usize),
    /// 第几种情况的第几个成员不是数据。
    NotData(usize, usize),
    /// 第几种情况的第几个成员提到了不排在它前面的定义。
    Later(usize, usize),
    /// 展开以后太大、套得太深。
    TooBig,
}

impl TypeDef {
    /// `id` 是它在程序的类型表里排第几。`record` 是说它在源程序里写成 struct（只影响印出来的样子）。
    pub fn new(id: u32, name: &str, record: bool, variants: Vec<VariantDef>) -> Result<TypeDef, DefError> {
        match variants.as_slice() {
            [] => return Err(DefError::Empty),
            [only] if only.fields.is_empty() => return Err(DefError::Empty),
            many if many.len() > MAX_VARIANTS => return Err(DefError::Variants),
            _ => {}
        }
        // 里面提到的定义都比 `id` 小：每个定义自己守着这一条，所以只用看最外面一层提到的。
        fn earlier(t: &Ty, id: u32) -> bool {
            match t {
                Ty::Def(d) => d.id < id,
                Ty::Option(t) | Ty::Seq(t) | Ty::Array(t, _) => earlier(t, id),
                Ty::Result(t, e) => earlier(t, id) && earlier(e, id),
                Ty::Tuple(items) => items.iter().all(|t| earlier(t, id)),
                Ty::Int | Ty::Bool | Ty::Str | Ty::Unit | Ty::Never | Ty::Finding | Ty::Outcome | Ty::Change | Ty::FsError | Ty::Listener | Ty::Proc | Ty::Byte | Ty::Param(_) => true,
            }
        }
        let (mut nodes, mut depth, mut text) = (1usize, 1usize, false);
        for (v, variant) in variants.iter().enumerate() {
            if variant.fields.len() > MAX_FIELDS || (!variant.names.is_empty() && variant.names.len() != variant.fields.len()) {
                return Err(DefError::Fields(v));
            }
            for (i, field) in variant.fields.iter().enumerate() {
                let Some((n, d)) = field.size() else { return Err(DefError::TooBig) };
                if !field.is_data() {
                    return Err(DefError::NotData(v, i));
                }
                if !earlier(field, id) {
                    return Err(DefError::Later(v, i));
                }
                nodes = nodes.saturating_add(n);
                depth = depth.max(d.saturating_add(1));
                text |= field.has_text();
            }
        }
        if nodes > MAX_TY_NODES || depth > MAX_TY_DEPTH {
            return Err(DefError::TooBig);
        }
        Ok(TypeDef { id, name: name.to_string(), record, variants, nodes, depth, text })
    }

    /// 它在程序的类型表里排第几。
    pub fn id(&self) -> u32 {
        self.id
    }

    /// 源程序里的名字；从程序包里读出来的没有名字。
    pub fn name(&self) -> &str {
        &self.name
    }

    /// 源程序里是不是写成 struct 的。
    pub fn record(&self) -> bool {
        self.record
    }

    pub fn variants(&self) -> &[VariantDef] {
        &self.variants
    }

    /// 只有一种情况的定义（struct）的各个成员；不止一种情况的没有。
    pub fn only(&self) -> Option<&VariantDef> {
        match self.variants.as_slice() {
            [only] => Some(only),
            _ => None,
        }
    }

    /// 同一个定义，换一个编号、换一个名字、换一批成员的类型（成员个数不变）：前端把用到的定义重新排号的时候用。
    pub fn renumbered(&self, id: u32, name: &str, mut field: impl FnMut(&Ty) -> Ty) -> Result<TypeDef, DefError> {
        let variants = self.variants.iter().map(|v| VariantDef { name: v.name.clone(), fields: v.fields.iter().map(&mut field).collect(), names: v.names.clone() }).collect();
        TypeDef::new(id, name, self.record, variants)
    }
}

/// 是不是同一个定义：编号一样，各种情况的成员类型一样。名字不看（程序包里没有名字）。
impl PartialEq for TypeDef {
    fn eq(&self, other: &TypeDef) -> bool {
        self.id == other.id && self.variants.len() == other.variants.len() && self.variants.iter().zip(&other.variants).all(|(a, b)| a.fields == b.fields)
    }
}

impl Eq for TypeDef {}

impl Ty {
    pub fn option(inner: Ty) -> Ty {
        Ty::Option(Box::new(inner))
    }

    pub fn result(ok: Ty, err: Ty) -> Ty {
        Ty::Result(Box::new(ok), Box::new(err))
    }

    pub fn seq(item: Ty) -> Ty {
        Ty::Seq(Box::new(item))
    }

    pub fn array(item: Ty, max: u32) -> Ty {
        Ty::Array(Box::new(item), max)
    }

    pub fn def(def: TypeDef) -> Ty {
        Ty::Def(Arc::new(def))
    }

    /// 这个类型在不在上限以内（[`MAX_TY_NODES`]、[`MAX_TY_DEPTH`]）。数到超了就停，不会把一个巨大的类型走完。
    pub fn fits(&self) -> bool {
        self.size().is_some()
    }

    /// 这个类型由多少个部分组成、套了多少层；超了上限就是 `None`。
    /// 自己定义的类型照展开以后的算（造它的时候已经量好了，这里不往里走）。
    pub fn size(&self) -> Option<(usize, usize)> {
        /// 给出这一支最深到第几层。
        fn walk(ty: &Ty, depth: usize, left: &mut usize) -> Option<usize> {
            if depth > MAX_TY_DEPTH || *left == 0 {
                return None;
            }
            *left -= 1;
            match ty {
                Ty::Option(t) | Ty::Seq(t) | Ty::Array(t, _) => walk(t, depth + 1, left),
                Ty::Result(t, e) => Some(walk(t, depth + 1, left)?.max(walk(e, depth + 1, left)?)),
                Ty::Tuple(items) => items.iter().try_fold(depth, |deepest, t| Some(deepest.max(walk(t, depth + 1, left)?))),
                Ty::Def(d) => {
                    // 它自己的那一个部分上面已经数过了。
                    *left = left.checked_sub(d.nodes - 1)?;
                    Some(depth + d.depth - 1).filter(|deepest| *deepest <= MAX_TY_DEPTH)
                }
                Ty::Int | Ty::Bool | Ty::Str | Ty::Unit | Ty::Never | Ty::Finding | Ty::Outcome | Ty::Change | Ty::FsError | Ty::Listener | Ty::Proc | Ty::Byte | Ty::Param(_) => Some(depth),
            }
        }
        let mut left = MAX_TY_NODES;
        let depth = walk(self, 1, &mut left)?;
        Some((MAX_TY_NODES - left, depth))
    }

    /// 探针能交出去的值：数字、布尔、文字，和由它们拼成的 Option、Result、元组、自己定义的类型。
    /// 一串值（`Seq`）、数组、结论、系统里的东西都不行。数组的成员、函数的参数和返回值也只能是这样的值。
    /// 类型参数不算：它只在查泛型函数的定义时出现，那里另有一套说法（见 `wye-types`）；到了这里还带着它的程序不成样子。
    pub fn is_data(&self) -> bool {
        match self {
            // 自己定义的类型，成员都是数据：造它的时候核对过。
            Ty::Int | Ty::Bool | Ty::Str | Ty::Def(_) => true,
            Ty::Option(t) => t.is_data(),
            Ty::Result(t, e) => t.is_data() && e.is_data(),
            Ty::Tuple(items) => items.iter().all(Ty::is_data),
            Ty::Unit | Ty::Never | Ty::Finding | Ty::Outcome | Ty::Change | Ty::FsError | Ty::Listener | Ty::Proc | Ty::Byte | Ty::Seq(_) | Ty::Array(..) | Ty::Param(_) => false,
        }
    }

    /// 能不能当缓冲区的成员：数据，或者字节。
    pub fn is_member(&self) -> bool {
        matches!(self, Ty::Byte) || self.is_data()
    }

    /// 缓冲区的成员是这种类型的话，放进去、取出来的值是什么类型：字节是 `Int`，别的就是它自己。
    pub fn member(&self) -> &Ty {
        if matches!(self, Ty::Byte) { &Ty::Int } else { self }
    }

    /// 这种值是不是要恰好用一次：回执、修复的结论，和里面装着它们的 `Option`、`Result`。
    ///
    /// 这样的值不是数据：进不了函数、数组、元组，放它的变量不可变，模式里不能用 `_` 把它丢掉。
    /// 每条路上它恰好交代一次，由类型那一层顺着程序的每条路核对（前端和几丁各一份）。
    pub fn once(&self) -> bool {
        match self {
            Ty::Change | Ty::Outcome => true,
            Ty::Option(t) | Ty::Seq(t) | Ty::Array(t, _) => t.once(),
            Ty::Result(t, e) => t.once() || e.once(),
            Ty::Tuple(items) => items.iter().any(Ty::once),
            Ty::Int | Ty::Bool | Ty::Str | Ty::Unit | Ty::Never | Ty::Finding | Ty::FsError | Ty::Listener | Ty::Proc | Ty::Byte | Ty::Param(_) | Ty::Def(_) => false,
        }
    }

    /// 这种值里有没有数组。有的话，它只能放在不可变的变量里。
    pub fn has_array(&self) -> bool {
        match self {
            Ty::Array(..) => true,
            Ty::Option(t) | Ty::Seq(t) => t.has_array(),
            Ty::Result(t, e) => t.has_array() || e.has_array(),
            Ty::Tuple(items) => items.iter().any(Ty::has_array),
            Ty::Int | Ty::Bool | Ty::Str | Ty::Unit | Ty::Never | Ty::Finding | Ty::Outcome | Ty::Change | Ty::FsError | Ty::Listener | Ty::Proc | Ty::Byte | Ty::Param(_) | Ty::Def(_) => false,
        }
    }

    /// 这种值里有没有类型参数。有的话，它只能出现在泛型函数的定义里。
    pub fn has_param(&self) -> bool {
        match self {
            Ty::Param(_) => true,
            Ty::Option(t) | Ty::Seq(t) | Ty::Array(t, _) => t.has_param(),
            Ty::Result(t, e) => t.has_param() || e.has_param(),
            Ty::Tuple(items) => items.iter().any(Ty::has_param),
            Ty::Int | Ty::Bool | Ty::Str | Ty::Unit | Ty::Never | Ty::Finding | Ty::Outcome | Ty::Change | Ty::FsError | Ty::Listener | Ty::Proc | Ty::Byte | Ty::Def(_) => false,
        }
    }

    /// 这种值里有没有提到自己定义的类型。
    pub fn has_def(&self) -> bool {
        match self {
            Ty::Def(_) => true,
            Ty::Option(t) | Ty::Seq(t) | Ty::Array(t, _) => t.has_def(),
            Ty::Result(t, e) => t.has_def() || e.has_def(),
            Ty::Tuple(items) => items.iter().any(Ty::has_def),
            Ty::Int | Ty::Bool | Ty::Str | Ty::Unit | Ty::Never | Ty::Finding | Ty::Outcome | Ty::Change | Ty::FsError | Ty::Listener | Ty::Proc | Ty::Byte | Ty::Param(_) => false,
        }
    }

    /// 这种值里有没有文字。带契约的函数，这样的参数要写明最长多少字节。
    pub fn has_text(&self) -> bool {
        match self {
            Ty::Str => true,
            Ty::Option(t) | Ty::Seq(t) | Ty::Array(t, _) => t.has_text(),
            Ty::Result(t, e) => t.has_text() || e.has_text(),
            Ty::Tuple(items) => items.iter().any(Ty::has_text),
            Ty::Def(d) => d.text,
            Ty::Int | Ty::Bool | Ty::Unit | Ty::Never | Ty::Finding | Ty::Outcome | Ty::Change | Ty::FsError | Ty::Listener | Ty::Proc | Ty::Byte | Ty::Param(_) => false,
        }
    }

    /// 不带参数的名字：`Option<Str>` 是 `Option`。
    pub fn head(&self) -> &'static str {
        match self {
            Ty::Int => "Int",
            Ty::Bool => "Bool",
            Ty::Str => "Str",
            Ty::Unit => "()",
            Ty::Never => "Never",
            Ty::Finding => "Finding",
            Ty::Outcome => "Outcome",
            Ty::Change => "Change",
            Ty::FsError => "FsError",
            Ty::Listener => "Listener",
            Ty::Proc => "Proc",
            Ty::Byte => "Byte",
            Ty::Option(_) => "Option",
            Ty::Result(..) => "Result",
            Ty::Seq(_) => "Seq",
            Ty::Array(..) => "Array",
            Ty::Tuple(_) => "元组",
            Ty::Param(_) => "类型参数",
            Ty::Def(_) => "自己定义的类型",
        }
    }
}

/// 源程序里的写法：`Option<(Str, Str)>`。
impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Ty::Option(t) => write!(f, "Option<{t}>"),
            Ty::Result(t, e) => write!(f, "Result<{t}, {e}>"),
            Ty::Seq(t) => write!(f, "Seq<{t}>"),
            Ty::Array(t, max) => write!(f, "[{t}; max {max}]"),
            Ty::Tuple(items) => {
                f.write_str("(")?;
                for (i, t) in items.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{t}")?;
                }
                f.write_str(")")
            }
            Ty::Param(letter) => write!(f, "{}", *letter as char),
            // 从程序包里读出来的没有名字：印它在类型表里排第几。
            Ty::Def(d) if d.name.is_empty() => write!(f, "类型#{}", d.id),
            // 从程序包里读出来的没有名字：说它在类型表里排第几，和核心表示的文字写法一样。
            Ty::Def(d) if d.name.is_empty() => write!(f, "%{}", d.id),
            Ty::Def(d) => f.write_str(&d.name),
            plain => f.write_str(plain.head()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn types_print_the_way_they_are_written() {
        assert_eq!(Ty::option(Ty::Tuple(vec![Ty::Str, Ty::Int])).to_string(), "Option<(Str, Int)>");
        assert_eq!(Ty::result(Ty::seq(Ty::Str), Ty::FsError).to_string(), "Result<Seq<Str>, FsError>");
        assert_eq!(Ty::Unit.to_string(), "()");
        assert_eq!(Ty::option(Ty::array(Ty::Str, 8)).to_string(), "Option<[Str; max 8]>");
    }

    #[test]
    fn arrays_are_not_data_and_are_found_wherever_they_hide() {
        let parts = Ty::array(Ty::Str, 8);
        assert!(!parts.is_data() && parts.has_array() && parts.has_text());
        assert!(Ty::option(parts.clone()).has_array() && Ty::Tuple(vec![Ty::Int, parts.clone()]).has_array());
        assert!(!Ty::option(Ty::Tuple(vec![Ty::Str, Ty::Int])).has_array());
        assert!(!Ty::array(Ty::Int, 3).has_text() && parts.fits());
    }

    #[test]
    fn receipts_and_outcomes_are_used_once_wherever_they_hide() {
        assert!(Ty::Change.once() && Ty::Outcome.once() && !Ty::Finding.once());
        let handed = Ty::result(Ty::option(Ty::Change), Ty::FsError);
        assert!(handed.once() && handed.fits() && !handed.is_data() && !handed.has_text() && !handed.has_array());
        assert_eq!(handed.to_string(), "Result<Option<Change>, FsError>");
        assert!(!Ty::result(Ty::option(Ty::Int), Ty::FsError).once() && !Ty::Tuple(vec![Ty::Str, Ty::Int]).once());
        // 不是数据：函数收不了、交不出，数组里放不了。
        assert!(!Ty::Change.is_data() && !Ty::option(Ty::Change).is_data() && !Ty::Outcome.is_data());
    }

    #[test]
    fn a_type_parameter_is_not_data_and_prints_as_its_letter() {
        let t = Ty::Param(b'T');
        assert_eq!(Ty::option(Ty::Tuple(vec![t.clone(), Ty::Param(b'U')])).to_string(), "Option<(T, U)>");
        assert!(t.has_param() && Ty::result(Ty::Int, Ty::option(t.clone())).has_param() && !Ty::option(Ty::Str).has_param());
        // 到了核心表示这一侧，带着类型参数的都不算数据：函数收不了、交不出，数组里放不了。
        assert!(!t.is_data() && !Ty::option(t.clone()).is_data() && !t.has_text() && !t.has_array() && t.fits());
    }

    fn token() -> TypeDef {
        let fields = vec![Ty::Int, Ty::Str, Ty::option(Ty::Int)];
        TypeDef::new(0, "Token", true, vec![VariantDef { name: "Token".into(), fields, names: vec!["kind".into(), "text".into(), "value".into()] }]).unwrap()
    }

    fn unit(name: &str) -> VariantDef {
        VariantDef { name: name.into(), fields: Vec::new(), names: Vec::new() }
    }

    fn one(name: &str, field: Ty) -> VariantDef {
        VariantDef { name: name.into(), fields: vec![field], names: Vec::new() }
    }

    #[test]
    fn a_defined_type_is_data_and_knows_its_own_size() {
        let token = Ty::def(token());
        // 1（它自己）+ Int + Str + Option<Int> 的两个部分 = 5 个，最深 3 层。
        assert_eq!(token.size(), Some((5, 3)));
        assert!(token.is_data() && token.has_text() && token.has_def() && !token.has_array() && !token.once() && !token.has_param() && token.fits());
        assert_eq!(token.to_string(), "Token");
        assert_eq!(Ty::option(token.clone()).size(), Some((6, 4)));
        let lex = TypeDef::new(1, "Lex", false, vec![one("Word", token.clone()), one("Number", Ty::Int), unit("End")]).unwrap();
        assert_eq!((lex.id(), lex.variants().len(), lex.only().is_none(), lex.record()), (1, 3, true, false));
        let lex = Ty::def(lex);
        assert_eq!(lex.size(), Some((7, 4)));
        assert!(lex.has_text() && Ty::Tuple(vec![Ty::Int, lex.clone()]).has_def() && !Ty::option(Ty::Int).has_def());
        // 没有文字的定义。
        let kind = Ty::def(TypeDef::new(0, "Kind", false, vec![unit("A"), unit("B")]).unwrap());
        assert!(!kind.has_text() && kind.size() == Some((1, 1)));
        // 从程序包里读出来的没有名字。
        assert_eq!(Ty::def(TypeDef::new(3, "", false, vec![unit(""), unit("")]).unwrap()).to_string(), "类型#3");
    }

    #[test]
    fn two_definitions_are_the_same_by_number_and_shape_not_by_name() {
        let a = token();
        let renamed = TypeDef::new(0, "", false, vec![VariantDef { name: String::new(), fields: vec![Ty::Int, Ty::Str, Ty::option(Ty::Int)], names: Vec::new() }]).unwrap();
        assert_eq!(a, renamed);
        assert_ne!(a, a.renumbered(1, a.name(), Ty::clone).unwrap());
        let other = TypeDef::new(0, "Token", true, vec![VariantDef { name: "Token".into(), fields: vec![Ty::Int, Ty::Str, Ty::option(Ty::Str)], names: Vec::new() }]).unwrap();
        assert_ne!(a, other);
        assert_ne!(Ty::def(a.clone()), Ty::def(other));
        assert_eq!(Ty::def(a), Ty::def(renamed));
    }

    #[test]
    fn a_definition_that_is_not_well_formed_cannot_be_made() {
        let make = |id, variants| TypeDef::new(id, "T", false, variants).map(|_| ());
        assert_eq!(make(0, Vec::new()), Err(DefError::Empty));
        // 只有一种情况、又不带成员：什么都没有说。
        assert_eq!(make(0, vec![unit("Only")]), Err(DefError::Empty));
        assert_eq!(make(0, vec![unit("A"), unit("B")]), Ok(()));
        assert_eq!(make(0, (0..=MAX_VARIANTS).map(|_| unit("V")).collect()), Err(DefError::Variants));
        assert_eq!(make(0, (0..MAX_VARIANTS).map(|_| unit("V")).collect()), Ok(()));
        let wide = |n: usize| VariantDef { name: "W".into(), fields: vec![Ty::Int; n], names: Vec::new() };
        assert_eq!(make(0, vec![unit("A"), wide(MAX_FIELDS + 1)]), Err(DefError::Fields(1)));
        assert_eq!(make(0, vec![wide(MAX_FIELDS)]), Ok(()));
        assert_eq!(make(0, vec![VariantDef { name: "S".into(), fields: vec![Ty::Int, Ty::Int], names: vec!["a".into()] }]), Err(DefError::Fields(0)));
        // 成员只能是数据：数组、一串值、结论、回执、没有值的都不行。
        for bad in [Ty::array(Ty::Int, 3), Ty::seq(Ty::Str), Ty::Finding, Ty::Change, Ty::Unit, Ty::Never, Ty::FsError, Ty::Param(b'T'), Ty::option(Ty::array(Ty::Int, 2))] {
            assert_eq!(make(0, vec![unit("A"), VariantDef { name: "B".into(), fields: vec![Ty::Int, bad.clone()], names: Vec::new() }]), Err(DefError::NotData(1, 1)), "{bad}");
        }
        // 只能提到排在前面的定义：自己套自己、提到后面的，都造不出来。
        let first = Ty::def(token());
        assert_eq!(make(0, vec![one("A", first.clone()), unit("B")]), Err(DefError::Later(0, 0)));
        assert_eq!(make(1, vec![unit("A"), one("B", Ty::option(first.clone()))]), Ok(()));
        // 展开以后的大小有上限：一层套一层，每层 8 个，第三层就超了。
        let pack = |id: u32, inner: Ty| TypeDef::new(id, "P", true, vec![VariantDef { name: "P".into(), fields: vec![inner; 8], names: Vec::new() }]);
        let p1 = Ty::def(pack(0, Ty::Int).unwrap());
        let p2 = Ty::def(pack(1, p1.clone()).unwrap());
        assert_eq!((p1.size(), p2.size()), (Some((9, 2)), Some((73, 3))));
        assert_eq!(pack(2, p2.clone()).map(|_| ()), Err(DefError::TooBig));
        // 用的地方也一样卡：四个 73 的放进元组是 293 个部分。
        assert!(Ty::Tuple(vec![p2.clone(), p2.clone(), p2.clone()]).fits() && !Ty::Tuple(vec![p2.clone(), p2.clone(), p2.clone(), p2.clone()]).fits());
        // 套的层数也一样：63 层 Option 里放一个两层的定义，正好超。
        let wrap = |n: usize, inner: Ty| (0..n).fold(inner, |t, _| Ty::option(t));
        assert!(wrap(MAX_TY_DEPTH - 2, p1.clone()).fits() && !wrap(MAX_TY_DEPTH - 1, p1.clone()).fits());
        let deep = wrap(MAX_TY_DEPTH - 2, Ty::Int);
        assert_eq!(make(0, vec![one("A", deep.clone()), unit("B")]), Ok(()));
        assert_eq!(make(0, vec![one("A", Ty::option(deep)), unit("B")]), Err(DefError::TooBig));
    }

    #[test]
    fn a_type_has_a_size_limit() {
        let wrap = |n: usize| (0..n).fold(Ty::Int, |t, _| Ty::option(t));
        // 套 63 层 Option 再加最里面的 Int，正好 64 层。
        assert!(wrap(MAX_TY_DEPTH - 1).fits() && !wrap(MAX_TY_DEPTH).fits());
        // 8 个成员的元组套三层：1 + 8 + 64 + 512 个部分，超了；套两层是 73 个。
        let pack = |n: usize| (0..n).fold(Ty::Int, |t, _| Ty::Tuple(vec![t; MAX_TUPLE]));
        assert!(pack(2).fits() && !pack(3).fits());
        // 正好 256 个部分可以，257 个不行：一个元组带 8 个成员，其中 k 个是 Option<Int>。
        let flat = |extra: usize| Ty::Tuple((0..MAX_TUPLE).map(|_| Ty::Tuple((0..MAX_TUPLE).map(|_| Ty::Tuple(vec![Ty::Int; 2])).collect())).chain((0..extra).map(|_| Ty::Int)).collect());
        // 1 + 8 × (1 + 8 × 3) = 201 个，再加 extra 个。
        assert!(flat(55).fits() && !flat(56).fits());
    }
}
