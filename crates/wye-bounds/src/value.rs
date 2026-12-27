//! 一个值“最多是什么样”：整数在什么范围里，文字最长多少、是从哪段文字里切出来的，一串值最多多少项。
//!
//! 这里的每一条都是往宽里说的：说一个数在 0 到 100 之间，它实际可以只取到 3；但不能反过来。

use wye_core::ir::LocalId;

/// 一个整数的范围，两头都含。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Range {
    pub lo: i64,
    pub hi: i64,
}

impl Range {
    /// 什么都不知道。
    pub const FULL: Range = Range { lo: i64::MIN, hi: i64::MAX };

    pub fn one(v: i64) -> Range {
        Range { lo: v, hi: v }
    }

    /// 两种情况都可能：取能包住两个范围的最小范围。
    pub fn hull(self, other: Range) -> Range {
        Range { lo: self.lo.min(other.lo), hi: self.hi.max(other.hi) }
    }

    /// 两个条件都成立：取重叠的部分。没有重叠就是 `None`。
    pub fn meet(self, other: Range) -> Option<Range> {
        let (lo, hi) = (self.lo.max(other.lo), self.hi.min(other.hi));
        (lo <= hi).then_some(Range { lo, hi })
    }
}

/// 一段文字。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Text {
    /// 它是从哪个变量里的文字切出来的（或者就是那个变量）：长度不超过那段文字现在的长度。
    pub root: Option<LocalId>,
    /// 最长多少字节。
    pub max: u64,
}

impl Text {
    pub fn join(self, other: Text) -> Text {
        Text { root: if self.root == other.root { self.root } else { None }, max: self.max.max(other.max) }
    }
}

/// 一串值有多少项。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Count {
    /// 最多这么多项。
    pub max: u64,
    /// 这串值是从这段文字里切出来的（`lines`、`split`）：项数不超过它的长度加一，各项的长度加起来不超过它的长度。
    /// 目录下的一串文件也记在这里：各个文件的内容加起来不超过它的长度（项数另有上限）。
    /// 端口表、进程表不是切出来的，这里是 `None`。
    pub text: Option<Text>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Abs {
    /// 这里不会有值：`return` 之类的表达式，或者 `None` 里面那个不存在的成员。
    Nothing,
    /// 不用记什么的值：`Bool`、`()`、`Finding`、`FsError`、`Listener`、`Proc`。
    Plain,
    Int(Range),
    Str(Text),
    /// `Option`：如果是 `Some`，里面是什么样。
    Opt(Box<Abs>),
    /// `Result`：`Ok` 里面、`Err` 里面各是什么样。
    Res(Box<Abs>, Box<Abs>),
    Tuple(Vec<Abs>),
    /// 一串值：每一项是什么样，一共多少项。
    Seq(Box<Abs>, Count),
    /// 数组：每个成员是什么样，有几个成员。
    Arr(Box<Abs>, Range),
    /// 自己定义的类型：每种情况一项，里面是这种情况各个成员的样子（不是这种情况的，成员都是 `Nothing`）。
    Form(Vec<Vec<Abs>>),
}

/// 两条路各给出一个值，合起来是什么样。两个值的形状对不上就是 `None`（类型检查过的程序里不会出现）。
pub(crate) fn join(a: Abs, b: Abs) -> Option<Abs> {
    Some(match (a, b) {
        (Abs::Nothing, x) | (x, Abs::Nothing) => x,
        (Abs::Plain, Abs::Plain) => Abs::Plain,
        (Abs::Int(x), Abs::Int(y)) => Abs::Int(x.hull(y)),
        (Abs::Str(x), Abs::Str(y)) => Abs::Str(x.join(y)),
        (Abs::Opt(x), Abs::Opt(y)) => Abs::Opt(Box::new(join(*x, *y)?)),
        (Abs::Arr(x, m), Abs::Arr(y, n)) => Abs::Arr(Box::new(join(*x, *y)?), m.hull(n)),
        (Abs::Res(x, e), Abs::Res(y, f)) => Abs::Res(Box::new(join(*x, *y)?), Box::new(join(*e, *f)?)),
        (Abs::Tuple(xs), Abs::Tuple(ys)) if xs.len() == ys.len() => Abs::Tuple(xs.into_iter().zip(ys).map(|(x, y)| join(x, y)).collect::<Option<Vec<_>>>()?),
        (Abs::Form(xs), Abs::Form(ys)) if xs.len() == ys.len() && xs.iter().zip(&ys).all(|(x, y)| x.len() == y.len()) => {
            Abs::Form(xs.into_iter().zip(ys).map(|(x, y)| x.into_iter().zip(y).map(|(x, y)| join(x, y)).collect::<Option<Vec<_>>>()).collect::<Option<Vec<_>>>()?)
        }
        (Abs::Seq(x, c), Abs::Seq(y, d)) => {
            let text = match (c.text, d.text) {
                (Some(s), Some(t)) => Some(s.join(t)),
                _ => None,
            };
            Abs::Seq(Box::new(join(*x, *y)?), Count { max: c.max.max(d.max), text })
        }
        _ => return None,
    })
}

/// 这些变量出了作用域：值里面不能再提到它们，只留下“最长多少”。
pub(crate) fn strip(abs: &mut Abs, gone: &[LocalId]) {
    strip_if(abs, &|r| gone.contains(&r));
}

/// 同上，出了作用域的是 `gone` 说“是”的那些变量。
pub(crate) fn strip_if(abs: &mut Abs, gone: &dyn Fn(LocalId) -> bool) {
    let forget = |t: &mut Text| {
        if t.root.is_some_and(gone) {
            t.root = None;
        }
    };
    match abs {
        Abs::Nothing | Abs::Plain | Abs::Int(_) => {}
        Abs::Str(t) => forget(t),
        Abs::Opt(x) | Abs::Arr(x, _) => strip_if(x, gone),
        Abs::Res(x, e) => {
            strip_if(x, gone);
            strip_if(e, gone);
        }
        Abs::Tuple(items) => items.iter_mut().for_each(|i| strip_if(i, gone)),
        Abs::Form(forms) => forms.iter_mut().flatten().for_each(|i| strip_if(i, gone)),
        Abs::Seq(x, count) => {
            strip_if(x, gone);
            if let Some(t) = &mut count.text {
                forget(t);
            }
        }
    }
}

/// 循环变量 `piece` 是从一段文字里切出来的一段，那段文字记在 `whole` 名下：值里提到 `piece` 的地方改成提 `whole`。
/// 切出来的一段不会比整段长，所以这样说还是对的。函数在循环里 `return` 出去的值靠这一条留住来历。
pub(crate) fn reroot(abs: &mut Abs, piece: LocalId, whole: Option<LocalId>) {
    let swap = |t: &mut Text| {
        if t.root == Some(piece) {
            t.root = whole;
        }
    };
    match abs {
        Abs::Nothing | Abs::Plain | Abs::Int(_) => {}
        Abs::Str(t) => swap(t),
        Abs::Opt(x) | Abs::Arr(x, _) => reroot(x, piece, whole),
        Abs::Res(x, e) => {
            reroot(x, piece, whole);
            reroot(e, piece, whole);
        }
        Abs::Tuple(items) => items.iter_mut().for_each(|i| reroot(i, piece, whole)),
        Abs::Form(forms) => forms.iter_mut().flatten().for_each(|i| reroot(i, piece, whole)),
        Abs::Seq(x, count) => {
            reroot(x, piece, whole);
            if let Some(t) = &mut count.text {
                swap(t);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn joining_only_ever_widens() {
        let (a, b) = (Range { lo: 0, hi: 10 }, Range { lo: -3, hi: 4 });
        assert_eq!(a.hull(b), Range { lo: -3, hi: 10 });
        assert_eq!(a.meet(b), Some(Range { lo: 0, hi: 4 }));
        assert_eq!(a.meet(Range::one(11)), None);
        let line = Text { root: Some(2), max: 100 };
        let word = Text { root: None, max: 7 };
        assert_eq!(line.join(line), line);
        assert_eq!(line.join(word), Text { root: None, max: 100 });
        assert_eq!(line.join(Text { root: Some(3), max: 200 }), Text { root: None, max: 200 });
        // “这里不会有值”和什么合起来都是对方：`None` 和 `Some(line)` 合起来，里面还是 line。
        let some = Abs::Opt(Box::new(Abs::Str(line)));
        assert_eq!(join(Abs::Opt(Box::new(Abs::Nothing)), some.clone()), Some(some.clone()));
        assert_eq!(join(Abs::Nothing, Abs::Nothing), Some(Abs::Nothing));
        assert_eq!(join(Abs::Int(a), Abs::Int(b)), Some(Abs::Int(Range { lo: -3, hi: 10 })));
        // 形状对不上：说不出合起来是什么。
        assert_eq!(join(Abs::Int(a), Abs::Plain), None);
        assert_eq!(join(Abs::Tuple(vec![Abs::Plain]), Abs::Tuple(vec![Abs::Plain, Abs::Plain])), None);
        // 自己定义的类型：一种情况一种情况地合，成员一个一个地合；不是这种情况的那边没有值。
        let int = |lo, hi| Abs::Int(Range { lo, hi });
        let a = Abs::Form(vec![vec![int(1, 2), Abs::Nothing], vec![Abs::Nothing]]);
        let b = Abs::Form(vec![vec![int(5, 6), Abs::Plain], vec![int(0, 0)]]);
        assert_eq!(join(a.clone(), b), Some(Abs::Form(vec![vec![int(1, 6), Abs::Plain], vec![int(0, 0)]])));
        assert_eq!(join(a.clone(), Abs::Form(vec![vec![int(1, 2)], vec![Abs::Nothing]])), None);
        assert_eq!(join(a.clone(), Abs::Form(vec![vec![int(1, 2), Abs::Nothing]])), None);
        assert_eq!(join(a, Abs::Tuple(vec![int(1, 2), Abs::Nothing])), None);
        // 两个数组：成员合起来，个数取能包住两边的范围。
        let arr = |text, lo, hi| Abs::Arr(Box::new(Abs::Str(text)), Range { lo, hi });
        assert_eq!(join(arr(line, 3, 3), arr(word, 0, 8)), Some(arr(Text { root: None, max: 100 }, 0, 8)));
        assert_eq!(join(arr(line, 3, 3), Abs::Plain), None);
        // 两串值：一串是切出来的，一串不是，合起来就只知道最多多少项。
        let cut = Abs::Seq(Box::new(Abs::Str(line)), Count { max: 101, text: Some(line) });
        let table = Abs::Seq(Box::new(Abs::Str(word)), Count { max: 500, text: None });
        assert_eq!(join(cut, table), Some(Abs::Seq(Box::new(Abs::Str(Text { root: None, max: 100 })), Count { max: 500, text: None })));
    }

    #[test]
    fn a_value_that_leaves_a_scope_forgets_what_was_declared_in_it() {
        let line = Text { root: Some(2), max: 100 };
        let mut v = Abs::Tuple(vec![Abs::Opt(Box::new(Abs::Str(line))), Abs::Seq(Box::new(Abs::Str(line)), Count { max: 101, text: Some(line) }), Abs::Str(Text { root: Some(5), max: 9 })]);
        strip(&mut v, &[2]);
        let bare = Text { root: None, max: 100 };
        assert_eq!(v, Abs::Tuple(vec![Abs::Opt(Box::new(Abs::Str(bare))), Abs::Seq(Box::new(Abs::Str(bare)), Count { max: 101, text: Some(bare) }), Abs::Str(Text { root: Some(5), max: 9 })]));
        // 从循环里带出去的一段：改成记在整段文字名下，最长多少不变；别的不动。
        let mut v = Abs::Tuple(vec![Abs::Opt(Box::new(Abs::Str(line))), Abs::Str(Text { root: Some(5), max: 9 })]);
        reroot(&mut v, 5, Some(2));
        assert_eq!(v, Abs::Tuple(vec![Abs::Opt(Box::new(Abs::Str(line))), Abs::Str(Text { root: Some(2), max: 9 })]));
        reroot(&mut v, 2, None);
        assert_eq!(v, Abs::Tuple(vec![Abs::Opt(Box::new(Abs::Str(bare))), Abs::Str(Text { root: None, max: 9 })]));
    }
}
