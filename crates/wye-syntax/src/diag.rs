//! 报错：哪里错了、错在哪、怎么改。
//!
//! 读报错的多半是模型（它会被原样回给模型重写），所以每条都要说人话，
//! 能给出改法的就给出改法。

use crate::span::{Source, Span};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diag {
    pub span: Span,
    pub msg: String,
    pub hint: Option<String>,
    /// 错在函数里面、而且是照着某一处调用给的值算出来的：那一处调用在哪里。
    pub via: Option<Span>,
}

impl Diag {
    pub fn new(span: Span, msg: impl Into<String>) -> Self {
        Diag { span, msg: msg.into(), hint: None, via: None }
    }

    /// 记下是照着哪一处调用算的。一层套一层调用进来的，留最里面那一处。
    pub fn via(mut self, call: Span) -> Self {
        self.via.get_or_insert(call);
        self
    }

    pub fn hint(mut self, hint: impl Into<String>) -> Self {
        self.hint = Some(hint.into());
        self
    }

    /// 渲染成带源码和箭头的几行文字。
    pub fn render(&self, src: &Source, file: &str) -> String {
        let pos = src.pos(self.span.start);
        let line = src.line_text(pos.line);
        let gutter = pos.line.to_string().len().max(2);
        // 箭头只画在第一行上；跨行的只标到行尾。
        let chars: Vec<char> = line.chars().collect();
        let from = (pos.col as usize - 1).min(chars.len());
        let end = src.pos(self.span.end);
        let to = if end.line == pos.line { (end.col as usize - 1).clamp(from, chars.len()) } else { chars.len() };
        // 很长的一行只印出错位置附近的一段，两头用 … 表示省略。
        let lo = if chars.len() > MAX_SHOWN { from.saturating_sub(MAX_SHOWN / 3) } else { 0 };
        let hi = (lo + MAX_SHOWN).min(chars.len());
        let to = to.min(hi).max(from);
        let head = if lo > 0 { "…" } else { "" };
        let tail = if hi < chars.len() { "…" } else { "" };
        let pad: usize = chars[lo..from].iter().map(|c| width(*c)).sum::<usize>() + head.len().min(1);
        let carets: usize = chars[from..to].iter().map(|c| width(*c)).sum::<usize>().max(1);
        let body: String = chars[lo..hi].iter().map(|c| if *c == '\t' { "    ".to_string() } else { c.to_string() }).collect();
        let shown = format!("{head}{body}{tail}");

        let mut out = format!("错误：{}\n", self.msg);
        out += &format!("{:gutter$}--> {file}:{}:{}\n", "", pos.line, pos.col);
        out += &format!("{:gutter$} |\n", "");
        out += &format!("{:>gutter$} | {shown}\n", pos.line);
        out += &format!("{:gutter$} | {}{}\n", "", " ".repeat(pad), "^".repeat(carets));
        if let Some(hint) = &self.hint {
            out += &format!("{:gutter$} = 提示：{hint}\n", "");
        }
        if let Some(call) = self.via {
            let at = src.pos(call.start);
            out += &format!("{:gutter$} = 函数是照着调用它的地方给的值来算的，这一次是 {file}:{}:{} 的调用\n", "", at.line, at.col);
        }
        out
    }
}

/// 报错里一行源码最多印这么多个字符。
const MAX_SHOWN: usize = 120;

/// 一个字符在等宽终端里占几格：汉字和全角符号占两格，制表符按四格画。
fn width(c: char) -> usize {
    match c as u32 {
        0x09 => 4,
        0x1100..=0x115F | 0x2E80..=0xA4CF | 0xAC00..=0xD7A3 | 0xF900..=0xFAFF | 0xFE30..=0xFE4F | 0xFF00..=0xFF60 | 0xFFE0..=0xFFE6 | 0x20000..=0x3FFFD => 2,
        _ => 1,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn carets_line_up_under_wide_characters() {
        let text = "a\n    x(\"读不到\") oops\n";
        let src = Source::new(text);
        let at = text.find("oops").unwrap();
        let out = Diag::new(Span::new(at, at + 4), "不认识").hint("删掉").render(&src, "t.wye");
        let lines: Vec<&str> = out.lines().collect();
        assert_eq!(lines[0], "错误：不认识");
        assert_eq!(lines[1], "  --> t.wye:2:14");
        assert_eq!(lines[3], " 2 |     x(\"读不到\") oops");
        // 三个汉字各占两格：箭头前面是 4 + 3 + 6 + 3 = 16 个空格。
        assert_eq!(lines[4], format!("   | {}^^^^", " ".repeat(16)));
        assert_eq!(lines[5], "   = 提示：删掉");
    }

    #[test]
    fn a_very_long_line_is_shown_as_a_window_around_the_error() {
        let text = format!("{}oops{}", "a + ".repeat(500), " + a".repeat(500));
        let src = Source::new(&text);
        let at = text.find("oops").unwrap();
        let out = Diag::new(Span::new(at, at + 4), "不认识").render(&src, "t.wye");
        let lines: Vec<&str> = out.lines().collect();
        assert_eq!(lines[1], "  --> t.wye:1:2001", "the position is still the real one");
        assert!(lines[3].chars().count() < 140, "{out}");
        assert!(lines[3].starts_with(" 1 | …") && lines[3].ends_with('…'), "{out}");
        let caret_at = lines[4].find('^').unwrap();
        assert_eq!(&lines[3][lines[3].char_indices().nth(caret_at).unwrap().0..][..4], "oops", "{out}");
        assert_eq!(lines[4].matches('^').count(), 4);
        // 短的一行不受影响；报错正好在很长一行的末尾也不越界。
        let end = Diag::new(Span::new(text.len(), text.len()), "到头了").render(&src, "t.wye");
        assert!(end.lines().nth(3).unwrap().starts_with(" 1 | …") && end.contains('^'), "{end}");
    }

    #[test]
    fn an_empty_span_still_gets_one_caret() {
        let src = Source::new("let x = 1");
        let out = Diag::new(Span::new(9, 9), "少了分号").render(&src, "t.wye");
        assert!(out.contains("t.wye:1:10"), "{out}");
        assert!(out.lines().nth(4).unwrap().ends_with(&format!("{}^", " ".repeat(9))), "{out}");
    }
}
