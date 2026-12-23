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

/// 一个程序用到的全部源文件：它自己，加上它引入的模块。
///
/// 各个文件的位置排在同一条数轴上：程序自己从 0 开始，读进来的模块一个接一个往后排，中间空一格。
/// 这样语法树、核心表示和报错里的位置还是一个数，后面几层都不用知道有几个文件；
/// 要给人看的时候，再从这里查回是哪个文件的第几行。
pub struct Sources {
    files: Vec<SourceFile>,
}

pub struct SourceFile {
    /// 给人看的名字，一般是路径。
    pub name: String,
    pub text: String,
    /// 这个文件的第一个字节排在数轴上的哪里。
    pub base: u32,
}

impl Sources {
    /// 只有程序自己；它引入的模块由 [`crate::modules::load`] 往里加。
    pub fn new(name: impl Into<String>, text: impl Into<String>) -> Self {
        Sources { files: vec![SourceFile { name: name.into(), text: text.into(), base: 0 }] }
    }

    /// 程序自己（或者单独检查的那个模块）。
    pub fn main(&self) -> &SourceFile {
        &self.files[0]
    }

    pub fn files(&self) -> &[SourceFile] {
        &self.files
    }

    /// 下一个文件会排在哪里。和前一个之间空一格：“文件结尾”这个位置不和下一个文件的开头重合。
    pub fn next_base(&self) -> u32 {
        let last = &self.files[self.files.len() - 1];
        last.base.saturating_add(u32::try_from(last.text.len()).unwrap_or(u32::MAX)).saturating_add(1)
    }

    /// 加一个文件，给出它排在哪里。
    pub fn add(&mut self, name: impl Into<String>, text: impl Into<String>) -> u32 {
        let base = self.next_base();
        self.files.push(SourceFile { name: name.into(), text: text.into(), base });
        base
    }

    /// 数轴上的一个位置在哪个文件里、是那个文件的第几个字节。
    pub fn locate(&self, offset: u32) -> (&SourceFile, u32) {
        let i = self.files.partition_point(|f| f.base <= offset).max(1) - 1;
        (&self.files[i], offset - self.files[i].base)
    }

    /// 是不是在程序自己的文件里（不在哪个模块里）。
    pub fn in_main(&self, offset: u32) -> bool {
        std::ptr::eq(self.locate(offset).0, self.main())
    }

    /// 哪个文件的第几行第几列。
    pub fn pos(&self, offset: u32) -> (&SourceFile, Pos) {
        let (file, local) = self.locate(offset);
        (file, Source::new(&file.text).pos(local))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn positions_in_several_files_share_one_line() {
        let mut all = Sources::new("a.wye", "ab\ncd");
        assert_eq!(all.next_base(), 6);
        assert_eq!(all.add("m.wye", "x\n读 y"), 6);
        assert_eq!(all.add("n.wye", ""), 6 + 7 + 1);
        let at = |offset| {
            let (file, pos) = all.pos(offset);
            (file.name.as_str(), pos.line, pos.col)
        };
        assert_eq!(at(0), ("a.wye", 1, 1));
        assert_eq!(at(5), ("a.wye", 2, 3), "the end of the first file is still the first file");
        assert_eq!(at(6), ("m.wye", 1, 1));
        assert_eq!(at(6 + 6), ("m.wye", 2, 3), "one Chinese character and a space come first");
        assert_eq!(at(14), ("n.wye", 1, 1));
        assert_eq!(at(u32::MAX), ("n.wye", 1, 1), "past the end: the last file, clamped");
        assert!(all.in_main(5) && !all.in_main(6));
    }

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
