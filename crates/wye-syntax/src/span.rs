//! 源文件里的位置。

/// 一段源文本：字节偏移，左闭右开。
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Span {
    pub start: u32,
    pub end: u32,
}

impl Span {
    pub fn new(start: usize, end: usize) -> Self {
        Span { start: start as u32, end: end as u32 }
    }

    /// 从自己的开头到 `other` 的结尾。
    pub fn to(self, other: Span) -> Span {
        Span { start: self.start, end: other.end.max(self.end) }
    }

    /// 自己结尾处的一个空位置（“这里少了点什么”）。
    pub fn after(self) -> Span {
        Span { start: self.end, end: self.end }
    }
}

/// 给人看的位置：行和列都从 1 开始，列按字符数（不是字节数），一个汉字算一列。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pos {
    pub line: u32,
    pub col: u32,
}

/// 源文本加上每行的起点，用来把字节偏移换成行列。
pub struct Source<'a> {
    pub text: &'a str,
    line_starts: Vec<u32>,
}

impl<'a> Source<'a> {
    pub fn new(text: &'a str) -> Self {
        let mut line_starts = vec![0];
        line_starts.extend(text.bytes().enumerate().filter(|(_, b)| *b == b'\n').map(|(i, _)| i as u32 + 1));
        Source { text, line_starts }
    }

    pub fn pos(&self, offset: u32) -> Pos {
        let offset = (offset as usize).min(self.text.len());
        let line = self.line_starts.partition_point(|s| *s as usize <= offset) - 1;
        let start = self.line_starts[line] as usize;
        // 偏移落在一个字符中间时（不应该发生）按字符开头算。
        let col = self.text[start..].char_indices().take_while(|(i, _)| start + i < offset).count();
        Pos { line: line as u32 + 1, col: col as u32 + 1 }
    }

    /// 第 `line` 行的文字（从 1 开始），不带行尾换行。
    pub fn line_text(&self, line: u32) -> &'a str {
        let i = line as usize - 1;
        let start = self.line_starts[i] as usize;
        let end = self.line_starts.get(i + 1).map_or(self.text.len(), |e| *e as usize);
        self.text[start..end].trim_end_matches(['\n', '\r'])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn columns_count_characters_not_bytes() {
        let src = Source::new("ab\n读不到 x\r\nz");
        assert_eq!(src.pos(0), Pos { line: 1, col: 1 });
        assert_eq!(src.pos(2), Pos { line: 1, col: 3 }, "end of line 1");
        assert_eq!(src.pos(3), Pos { line: 2, col: 1 });
        let x = src.text.find('x').unwrap() as u32;
        assert_eq!(src.pos(x), Pos { line: 2, col: 5 }, "three Chinese characters and a space come first");
        assert_eq!(src.line_text(2), "读不到 x");
        assert_eq!(src.pos(src.text.len() as u32), Pos { line: 3, col: 2 }, "end of file");
    }
}
