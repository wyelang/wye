//! 执行时的值。都是只读的数据，复制一个值只是多记一个指针：文字指着读进来的那块内容，一串值指着要切的那段文字。

use std::rc::Rc;

use crate::system::{FsFail, Listener, Proc};
use crate::{Finding, Outcome};

/// 一段文字：写在程序里的，或者读进来的（节点给的名字也算）。
#[derive(Clone)]
enum Whole<'p> {
    Program(&'p str),
    Read(Rc<str>),
}

/// 某段文字里的一截。
#[derive(Clone)]
pub struct Text<'p> {
    whole: Whole<'p>,
    start: usize,
    end: usize,
}

impl<'p> Text<'p> {
    pub fn literal(s: &'p str) -> Text<'p> {
        Text { whole: Whole::Program(s), start: 0, end: s.len() }
    }

    pub fn read(s: Rc<str>) -> Text<'p> {
        Text { start: 0, end: s.len(), whole: Whole::Read(s) }
    }

    pub fn as_str(&self) -> &str {
        let whole = match &self.whole {
            Whole::Program(s) => s,
            Whole::Read(s) => &**s,
        };
        // 两头都是从 `str` 的方法里得来的，一定落在字符的边界上。
        whole.get(self.start..self.end).unwrap_or_default()
    }

    pub fn len(&self) -> usize {
        self.end - self.start
    }

    /// 从第 `from` 个字节到第 `to` 个字节。
    pub fn cut(&self, from: usize, to: usize) -> Text<'p> {
        Text { whole: self.whole.clone(), start: self.start + from, end: self.start + to }
    }

    /// 第 `i` 个字节（从 0 数起）。没有这么多字节就是 `None`。
    pub fn byte(&self, i: i64) -> Option<u8> {
        self.as_str().as_bytes().get(usize::try_from(i).ok()?).copied()
    }

    /// 从第 `start` 个字节起的 `len` 个字节。越出去了、两头有一头切在半个字符上，都是 `None`：
    /// 文字从头到尾都是合法的 UTF-8，按字节切不出半个字符来。
    pub fn substr(&self, start: i64, len: i64) -> Option<Text<'p>> {
        let (start, len) = (usize::try_from(start).ok()?, usize::try_from(len).ok()?);
        let end = start.checked_add(len).filter(|end| *end <= self.len())?;
        let s = self.as_str();
        (s.is_char_boundary(start) && s.is_char_boundary(end)).then(|| self.cut(start, end))
    }

    pub fn trim(&self) -> Text<'p> {
        let s = self.as_str();
        let rest = s.trim_start();
        let from = s.len() - rest.len();
        self.cut(from, from + rest.trim_end().len())
    }
}

/// 一串值。从文字里切出来的那种不先切好：走到哪里切到哪里。
#[derive(Clone)]
pub enum Seq<'p> {
    Lines(Text<'p>),
    Split(Text<'p>, Text<'p>),
    Listeners(Rc<[Listener]>),
    Procs(Rc<[Proc]>),
    /// 一个目录下的文件，和它们的内容一共多少字节。每一项都是（名字，内容）。
    Files(Rc<[Value<'p>]>, usize),
}

impl<'p> Seq<'p> {
    /// 从头切一遍要扫多少字节。两张表不用切；目录下的一串文件不用切，但价目表上按内容的长度收。
    pub fn bytes(&self) -> usize {
        match self {
            Seq::Lines(t) | Seq::Split(t, _) => t.len(),
            Seq::Listeners(_) | Seq::Procs(_) => 0,
            Seq::Files(_, bytes) => *bytes,
        }
    }

    pub fn walk(&self) -> Walk<'p> {
        Walk { seq: self.clone(), at: 0, done: false }
    }
}

/// 正在走的一串值。
pub struct Walk<'p> {
    seq: Seq<'p>,
    /// 走到第几项，或者切到第几个字节。
    at: usize,
    done: bool,
}

impl<'p> Iterator for Walk<'p> {
    type Item = Value<'p>;

    fn next(&mut self) -> Option<Value<'p>> {
        let (text, sep) = match &self.seq {
            Seq::Listeners(all) => {
                self.at += 1;
                return (self.at <= all.len()).then(|| Value::Listener(all.clone(), self.at - 1));
            }
            Seq::Procs(all) => {
                self.at += 1;
                return (self.at <= all.len()).then(|| Value::Proc(all.clone(), self.at - 1));
            }
            Seq::Files(all, _) => {
                self.at += 1;
                return all.get(self.at - 1).cloned();
            }
            Seq::Lines(t) => (t, None),
            Seq::Split(t, sep) => (t, Some(sep.as_str())),
        };
        // 一行都没有的文字：切成行是零行；按分隔符切是一段空的。
        if self.done || (sep.is_none() && self.at == text.len()) {
            return None;
        }
        let rest = text.as_str().get(self.at..).unwrap_or_default();
        // 每次都从上一刀的后面接着找，所以整个走一遍只扫一遍。
        let found = match sep {
            None => rest.find('\n').map(|i| (i, 1)),
            // 空的分隔符不切。比剩下的文字还长的，不用找。
            Some(sep) if sep.is_empty() || sep.len() > rest.len() => None,
            Some(sep) => match sep.as_bytes() {
                // 只有一个字节的（最常见）按字符找，省掉每次为找一段文字做的准备。
                [b] => rest.find(char::from(*b)).map(|i| (i, 1)),
                _ => rest.find(sep).map(|i| (i, sep.len())),
            },
        };
        let from = self.at;
        let mut to = text.len();
        if let Some((i, cut)) = found {
            to = from + i;
            self.at = to + cut;
            // 一行的结尾是 \r\n 的话，\r 也不算在里面。
            if sep.is_none() && rest[..i].ends_with('\r') {
                to -= 1;
            }
        } else {
            self.done = true;
        }
        Some(Value::Str(text.cut(from, to)))
    }

    /// 跳过前 `n` 项。只数切口，不给跳过的每一项都造一个值：一步里最多能跳过 64 项，照着造会贵出十几倍。
    fn nth(&mut self, n: usize) -> Option<Value<'p>> {
        let text = match &self.seq {
            Seq::Listeners(_) | Seq::Procs(_) | Seq::Files(..) => {
                self.at = self.at.saturating_add(n);
                return self.next();
            }
            Seq::Lines(t) | Seq::Split(t, _) => t,
        };
        let Some(before) = n.checked_sub(1) else { return self.next() };
        let rest = text.as_str().get(self.at..).unwrap_or_default();
        let bytes = |b: u8| rest.bytes().enumerate().filter(|(_, x)| *x == b).nth(before).map(|(i, _)| i + 1);
        let cut = match &self.seq {
            Seq::Split(_, sep) => match sep.as_str().as_bytes() {
                [] => None,
                [b] => bytes(*b),
                _ => rest.match_indices(sep.as_str()).nth(before).map(|(i, sep)| i + sep.len()),
            },
            _ => bytes(b'\n'),
        };
        // 切口不到 n 个，就没有第 n 项（从 0 数）。
        match cut {
            Some(cut) if !self.done => self.at += cut,
            _ => self.done = true,
        }
        self.next()
    }
}

#[derive(Clone)]
pub enum Value<'p> {
    Unit,
    Int(i64),
    Bool(bool),
    Str(Text<'p>),
    Finding(Finding<'p>),
    /// 修复的结论，和交给它的回执（哪几处改动，见 [`Value::Change`]）。
    Outcome(Outcome<'p>, u32),
    /// 回执：这一次执行里做了的第几处改动，一处一位。并起来的回执是几位。
    Change(u32),
    FsError(FsFail),
    Listener(Rc<[Listener]>, usize),
    Proc(Rc<[Proc]>, usize),
    Option(Option<Rc<Value<'p>>>),
    Result(Result<Rc<Value<'p>>, Rc<Value<'p>>>),
    Tuple(Rc<[Value<'p>]>),
    Seq(Seq<'p>),
    /// 数组：成员早就算好了，造出来就不变。
    Array(Rc<[Value<'p>]>),
    /// 程序自己定义的类型的一个值：是第几种情况，和这种情况的各个成员。是哪个类型的，这里不记（几丁核对过类型）。
    Form(u32, Rc<[Value<'p>]>),
}

impl Value<'_> {
    pub fn option(v: Option<Self>) -> Self {
        Value::Option(v.map(Rc::new))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// 数组的内存是按“一个成员多宽”记账的（`wye_core::cost::width`），不是这里真正占的字节数。
    /// 真正占的是它的固定倍数：解释器里一个值多大，钉在这里，变大了要知道。
    #[test]
    fn a_value_is_a_fixed_size() {
        assert!(std::mem::size_of::<Value<'_>>() <= 80);
    }

    /// 一个值实际占多少字节：它自己一格，加上它另开的每一块（一块的头 16 字节，加上里面的每个值）。
    fn real(v: &Value<'_>) -> u64 {
        let slot = std::mem::size_of::<Value<'_>>() as u64;
        slot + match v {
            Value::Option(Some(inner)) | Value::Result(Ok(inner) | Err(inner)) => 16 + real(inner),
            Value::Tuple(items) | Value::Array(items) | Value::Form(_, items) => 16 + items.iter().map(real).sum::<u64>(),
            _ => 0,
        }
    }

    /// 自己定义的类型也一样：实际占的不超过账上那个数的二十五倍，套多少层都是。
    /// 账上每个自己定义的类型多记 8 字节（`cost::width`）就是为了这一条：不记的话，只有一个成员的类型一个套一个，
    /// 账上一直是 8 字节，这里每套一层多一块。
    #[test]
    fn own_types_weigh_a_fixed_multiple_of_the_account() {
        use wye_core::cost::width;
        use wye_core::ty::{Ty, TypeDef, VariantDef};
        let v = |fields: Vec<Ty>| VariantDef { name: String::new(), fields, names: Vec::new() };
        let form = |case: u32, items: Vec<Value<'static>>| Value::Form(case, items.into());
        let fits = |ty: &Ty, value: &Value<'_>| assert!(real(value) <= 25 * width(ty), "{ty}: 实际 {}，账上 {}", real(value), width(ty));

        // 三十二个只有一个成员的类型，一个套一个。
        let mut ty = Ty::def(TypeDef::new(0, "", true, vec![v(vec![Ty::Int])]).unwrap());
        let mut value = form(0, vec![Value::Int(1)]);
        fits(&ty, &value);
        for id in 1..32 {
            ty = Ty::def(TypeDef::new(id, "", true, vec![v(vec![ty])]).unwrap());
            value = form(0, vec![value]);
            fits(&ty, &value);
        }
        assert_eq!((width(&ty), real(&value)), (8 + 32 * 8, 80 + 32 * 96));

        // 成员最多的、一个成员都不带的那一种、隔着 Option 套的。
        let wide = Ty::def(TypeDef::new(0, "", true, vec![v(vec![Ty::Int; 16])]).unwrap());
        fits(&wide, &form(0, vec![Value::Int(1); 16]));
        let bare = Ty::def(TypeDef::new(0, "", false, vec![v(Vec::new()), v(vec![Ty::Int])]).unwrap());
        fits(&bare, &form(0, Vec::new()));
        fits(&bare, &form(1, vec![Value::Int(1)]));
        let inner = Ty::def(TypeDef::new(0, "", true, vec![v(vec![Ty::Bool])]).unwrap());
        let outer = Ty::def(TypeDef::new(1, "", true, vec![v(vec![Ty::option(inner.clone())])]).unwrap());
        fits(&inner, &form(0, vec![Value::Bool(true)]));
        fits(&outer, &form(0, vec![Value::option(Some(form(0, vec![Value::Bool(true)])))]));
    }

    fn pieces(seq: Seq<'_>) -> Vec<String> {
        seq.walk().map(|v| if let Value::Str(t) = v { t.as_str().to_string() } else { panic!() }).collect()
    }

    /// 和标准库切出来的一样；唯一的例外是空的分隔符，我们不切。
    #[test]
    fn cutting_agrees_with_the_standard_library() {
        for text in ["", "\n", "a", "a\n", "a\n\nb", "a\r\nb\r\n", "\r", "a\r", "\r\n", "一\n二", ",", "a,b,,c,", ",,", "a::b:::c", "::"] {
            let t = Text::read(text.into());
            assert_eq!(pieces(Seq::Lines(t.clone())), text.lines().collect::<Vec<_>>(), "{text:?}");
            for sep in [",", "::", "二", "\n", "a::b:::c::::"] {
                assert_eq!(pieces(Seq::Split(t.clone(), Text::literal(sep))), text.split(sep).collect::<Vec<_>>(), "{text:?} {sep:?}");
            }
            assert_eq!(pieces(Seq::Split(t.clone(), Text::literal(""))), [text]);
            // 直接取第 n 项，和一项一项走到那里，是同一项；取完接着走也一样。
            for seq in [Seq::Lines(t.clone()), Seq::Split(t.clone(), Text::literal(""))].into_iter().chain([",", "::", "二", "\n", ",,"].map(|sep| Seq::Split(t.clone(), Text::literal(sep)))) {
                let all = pieces(seq.clone());
                for n in 0..all.len() + 3 {
                    let mut walk = seq.walk();
                    let mut got: Vec<_> = walk.nth(n).into_iter().collect();
                    got.extend(walk);
                    let got: Vec<_> = got.iter().map(|v| if let Value::Str(t) = v { t.as_str() } else { panic!() }).collect();
                    assert_eq!(got, all[n.min(all.len())..], "{text:?} {n}");
                }
            }
            assert_eq!(t.trim().as_str(), text.trim());
        }
        let inner = Text::literal("xx a b xx").cut(2, 7);
        assert_eq!((inner.as_str(), inner.trim().as_str(), inner.len()), (" a b ", "a b", 5));
    }

    /// 按字节看：第几个字节、从哪里起的几个字节。和标准库按字节切出来的一样；切不成的（越出去、切在半个字上）是 `None`，不是崩。
    #[test]
    fn bytes_agree_with_the_standard_library() {
        for text in ["", "a", "abc", "一", "a一b", "é\u{301}", "\0\n", "🦀x"] {
            // 从头看的一段，和从更长的文字里切出来的一段，都要对。
            for t in [Text::read(text.into()), Text::read(format!("二{text}二").into()).cut(3, 3 + text.len())] {
                assert_eq!(t.as_str(), text);
                for i in -2..text.len() as i64 + 3 {
                    assert_eq!(t.byte(i), usize::try_from(i).ok().and_then(|i| text.as_bytes().get(i)).copied(), "{text:?} {i}");
                    for len in -2..text.len() as i64 + 3 {
                        let want = match (usize::try_from(i), usize::try_from(len)) {
                            (Ok(i), Ok(len)) => text.get(i..i + len),
                            _ => None,
                        };
                        assert_eq!(t.substr(i, len).as_ref().map(Text::as_str), want, "{text:?} {i} {len}");
                    }
                }
                for big in [i64::MAX, i64::MIN, i64::MAX - 1, 1 << 40] {
                    assert_eq!((t.byte(big), t.substr(big, 1).is_none(), t.substr(0, big).is_none(), t.substr(big, big).is_none()), (None, true, true, true));
                }
            }
        }
        // 切出来的还是原来那段文字里的一截：再切、再取，位置是对着这一截数的。
        let line = Text::literal("key=\"一 二\"");
        let value = line.substr(4, 9).unwrap();
        assert_eq!((value.as_str(), value.len(), value.byte(0), value.byte(8), value.byte(9)), ("\"一 二\"", 9, Some(b'"'), Some(b'"'), None));
        assert_eq!(value.substr(1, 7).unwrap().as_str(), "一 二");
        assert!(value.substr(2, 3).is_none() && value.substr(1, 2).is_none() && value.substr(1, 3).is_some());
    }
}
