//! 类型。阶段一的类型是一个封闭的集合，程序里不能自己定义。
//!
//! 除了两种，都是“纯数据”：可以随便复制，用几次都行。
//!
//! 那两种是回执（[`Ty::Change`]）和修复的结论（[`Ty::Outcome`]）：修复每做一处改动拿到一份回执，
//! 回执在每条路上都要**恰好交代一次**——交给结论（改动留下，或者改回去），或者并进另一份回执；
//! 不能丢、不能用两次。结论里装着回执，所以它也一样：算出来就得交出去。见 [`Ty::once`]。

use std::fmt;

/// 元组最多这么多个成员。
pub const MAX_TUPLE: usize = 8;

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
}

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

    /// 这个类型在不在上限以内（[`MAX_TY_NODES`]、[`MAX_TY_DEPTH`]）。数到超了就停，不会把一个巨大的类型走完。
    pub fn fits(&self) -> bool {
        fn walk(ty: &Ty, depth: usize, left: &mut usize) -> bool {
            if depth > MAX_TY_DEPTH || *left == 0 {
                return false;
            }
            *left -= 1;
            match ty {
                Ty::Option(t) | Ty::Seq(t) | Ty::Array(t, _) => walk(t, depth + 1, left),
                Ty::Result(t, e) => walk(t, depth + 1, left) && walk(e, depth + 1, left),
                Ty::Tuple(items) => items.iter().all(|t| walk(t, depth + 1, left)),
                Ty::Int | Ty::Bool | Ty::Str | Ty::Unit | Ty::Never | Ty::Finding | Ty::Outcome | Ty::Change | Ty::FsError | Ty::Listener | Ty::Proc | Ty::Param(_) => true,
            }
        }
        let mut left = MAX_TY_NODES;
        walk(self, 1, &mut left)
    }

    /// 探针能交出去的值：数字、布尔、文字，和由它们拼成的 Option、Result、元组。
    /// 一串值（`Seq`）、数组、结论、系统里的东西都不行。数组的成员、函数的参数和返回值也只能是这样的值。
    /// 类型参数不算：它只在查泛型函数的定义时出现，那里另有一套说法（见 `wye-types`）；到了这里还带着它的程序不成样子。
    pub fn is_data(&self) -> bool {
        match self {
            Ty::Int | Ty::Bool | Ty::Str => true,
            Ty::Option(t) => t.is_data(),
            Ty::Result(t, e) => t.is_data() && e.is_data(),
            Ty::Tuple(items) => items.iter().all(Ty::is_data),
            Ty::Unit | Ty::Never | Ty::Finding | Ty::Outcome | Ty::Change | Ty::FsError | Ty::Listener | Ty::Proc | Ty::Seq(_) | Ty::Array(..) | Ty::Param(_) => false,
        }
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
            Ty::Int | Ty::Bool | Ty::Str | Ty::Unit | Ty::Never | Ty::Finding | Ty::FsError | Ty::Listener | Ty::Proc | Ty::Param(_) => false,
        }
    }

    /// 这种值里有没有数组。有的话，它只能放在不可变的变量里。
    pub fn has_array(&self) -> bool {
        match self {
            Ty::Array(..) => true,
            Ty::Option(t) | Ty::Seq(t) => t.has_array(),
            Ty::Result(t, e) => t.has_array() || e.has_array(),
            Ty::Tuple(items) => items.iter().any(Ty::has_array),
            Ty::Int | Ty::Bool | Ty::Str | Ty::Unit | Ty::Never | Ty::Finding | Ty::Outcome | Ty::Change | Ty::FsError | Ty::Listener | Ty::Proc | Ty::Param(_) => false,
        }
    }

    /// 这种值里有没有类型参数。有的话，它只能出现在泛型函数的定义里。
    pub fn has_param(&self) -> bool {
        match self {
            Ty::Param(_) => true,
            Ty::Option(t) | Ty::Seq(t) | Ty::Array(t, _) => t.has_param(),
            Ty::Result(t, e) => t.has_param() || e.has_param(),
            Ty::Tuple(items) => items.iter().any(Ty::has_param),
            Ty::Int | Ty::Bool | Ty::Str | Ty::Unit | Ty::Never | Ty::Finding | Ty::Outcome | Ty::Change | Ty::FsError | Ty::Listener | Ty::Proc => false,
        }
    }

    /// 这种值里有没有文字。带契约的函数，这样的参数要写明最长多少字节。
    pub fn has_text(&self) -> bool {
        match self {
            Ty::Str => true,
            Ty::Option(t) | Ty::Seq(t) | Ty::Array(t, _) => t.has_text(),
            Ty::Result(t, e) => t.has_text() || e.has_text(),
            Ty::Tuple(items) => items.iter().any(Ty::has_text),
            Ty::Int | Ty::Bool | Ty::Unit | Ty::Never | Ty::Finding | Ty::Outcome | Ty::Change | Ty::FsError | Ty::Listener | Ty::Proc | Ty::Param(_) => false,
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
            Ty::Option(_) => "Option",
            Ty::Result(..) => "Result",
            Ty::Seq(_) => "Seq",
            Ty::Array(..) => "Array",
            Ty::Tuple(_) => "元组",
            Ty::Param(_) => "类型参数",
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
