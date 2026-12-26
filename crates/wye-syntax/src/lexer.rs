//! 词法：把源文本切成记号。

use crate::diag::Diag;
use crate::span::Span;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tok {
    Ident(String),
    Int(u64),
    Str(String),
    // 关键字
    Check,
    Let,
    Mut,
    If,
    Else,
    For,
    In,
    Match,
    Return,
    Break,
    Continue,
    True,
    False,
    /// 保留字：v0 不用，但留给以后的版本，现在就不能拿来当名字。
    Reserved(&'static str),
    // 符号
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Lt,
    Gt,
    Le,
    Ge,
    EqEq,
    Ne,
    Eq,
    PlusEq,
    MinusEq,
    StarEq,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Bang,
    AndAnd,
    OrOr,
    Amp,
    Pipe,
    Comma,
    Semi,
    Colon,
    ColonColon,
    Dot,
    DotDot,
    Arrow,
    FatArrow,
    Underscore,
    Eof,
}

impl Tok {
    /// 报错里怎么称呼这个记号。
    pub fn describe(&self) -> String {
        let sym = |s: &str| format!("`{s}`");
        match self {
            Tok::Ident(name) => format!("名字 `{name}`"),
            Tok::Int(n) => format!("数字 `{n}`"),
            Tok::Str(_) => "一个字符串".to_string(),
            Tok::Reserved(word) => format!("保留字 `{word}`"),
            Tok::Eof => "文件结尾".to_string(),
            Tok::Check => sym("check"),
            Tok::Let => sym("let"),
            Tok::Mut => sym("mut"),
            Tok::If => sym("if"),
            Tok::Else => sym("else"),
            Tok::For => sym("for"),
            Tok::In => sym("in"),
            Tok::Match => sym("match"),
            Tok::Return => sym("return"),
            Tok::Break => sym("break"),
            Tok::Continue => sym("continue"),
            Tok::True => sym("true"),
            Tok::False => sym("false"),
            Tok::LParen => sym("("),
            Tok::RParen => sym(")"),
            Tok::LBrace => sym("{"),
            Tok::RBrace => sym("}"),
            Tok::LBracket => sym("["),
            Tok::RBracket => sym("]"),
            Tok::Lt => sym("<"),
            Tok::Gt => sym(">"),
            Tok::Le => sym("<="),
            Tok::Ge => sym(">="),
            Tok::EqEq => sym("=="),
            Tok::Ne => sym("!="),
            Tok::Eq => sym("="),
            Tok::PlusEq => sym("+="),
            Tok::MinusEq => sym("-="),
            Tok::StarEq => sym("*="),
            Tok::Plus => sym("+"),
            Tok::Minus => sym("-"),
            Tok::Star => sym("*"),
            Tok::Slash => sym("/"),
            Tok::Percent => sym("%"),
            Tok::Bang => sym("!"),
            Tok::AndAnd => sym("&&"),
            Tok::OrOr => sym("||"),
            Tok::Amp => sym("&"),
            Tok::Pipe => sym("|"),
            Tok::Comma => sym(","),
            Tok::Semi => sym(";"),
            Tok::Colon => sym(":"),
            Tok::ColonColon => sym("::"),
            Tok::Dot => sym("."),
            Tok::DotDot => sym(".."),
            Tok::Arrow => sym("->"),
            Tok::FatArrow => sym("=>"),
            Tok::Underscore => sym("_"),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    pub tok: Tok,
    pub span: Span,
}

/// v0 不用、但现在就占住的词。小语言要是完整语言的真子集：
/// 今天能当变量名的词，以后不能变成关键字。
pub const RESERVED: [&str; 38] = [
    "fn", "struct", "enum", "impl", "trait", "type", "mod", "use", "pub", "const", "static", "while", "loop", "unsafe", "extern", "as", "where", "requires", "ensures", "invariant", "decreases", "proof",
    "axiom", "ghost", "linear", "move", "ref", "self", "Self", "super", "crate", "dyn", "async", "await", "yield", "try", "macro", "effect",
];

fn keyword(word: &str) -> Option<Tok> {
    Some(match word {
        "check" => Tok::Check,
        "let" => Tok::Let,
        "mut" => Tok::Mut,
        "if" => Tok::If,
        "else" => Tok::Else,
        "for" => Tok::For,
        "in" => Tok::In,
        "match" => Tok::Match,
        "return" => Tok::Return,
        "break" => Tok::Break,
        "continue" => Tok::Continue,
        "true" => Tok::True,
        "false" => Tok::False,
        "_" => Tok::Underscore,
        _ => return RESERVED.iter().find(|r| **r == word).copied().map(Tok::Reserved),
    })
}

/// 模型常把英文标点写成中文标点：认出来，直接告诉它换成哪个。
fn fullwidth(c: char) -> Option<&'static str> {
    Some(match c {
        '，' => ",",
        '；' => ";",
        '：' => ":",
        '（' => "(",
        '）' => ")",
        '｛' => "{",
        '｝' => "}",
        '“' | '”' => "\"",
        '‘' | '’' => "'",
        '。' => ".",
        '！' => "!",
        '＝' => "=",
        '　' => " ",
        _ => return None,
    })
}

pub fn lex(text: &str) -> Result<Vec<Token>, Diag> {
    Lexer { text, bytes: text.as_bytes(), i: 0, out: Vec::new() }.run()
}

struct Lexer<'a> {
    text: &'a str,
    bytes: &'a [u8],
    i: usize,
    out: Vec<Token>,
}

impl Lexer<'_> {
    fn at(&self, offset: usize) -> u8 {
        self.bytes.get(self.i + offset).copied().unwrap_or(0)
    }

    fn push(&mut self, tok: Tok, len: usize) {
        self.out.push(Token { tok, span: Span::new(self.i, self.i + len) });
        self.i += len;
    }

    fn run(mut self) -> Result<Vec<Token>, Diag> {
        loop {
            let c = self.at(0);
            let here = self.i;
            match c {
                0 if self.i >= self.bytes.len() => {
                    self.push(Tok::Eof, 0);
                    return Ok(self.out);
                }
                b' ' | b'\t' | b'\r' | b'\n' => self.i += 1,
                b'/' if self.at(1) == b'/' => {
                    while self.i < self.bytes.len() && self.at(0) != b'\n' {
                        self.i += 1;
                    }
                }
                b'/' if self.at(1) == b'*' => return Err(Diag::new(Span::new(here, here + 2), "Wye 没有 /* */ 这种注释").hint("注释用 //，每行一个")),
                b'b' if self.at(1) == b'\'' => self.byte()?,
                b'a'..=b'z' | b'A'..=b'Z' | b'_' => {
                    let len = self.bytes[here..].iter().take_while(|b| b.is_ascii_alphanumeric() || **b == b'_').count();
                    let word = &self.text[here..here + len];
                    let tok = keyword(word).unwrap_or_else(|| Tok::Ident(word.to_string()));
                    self.push(tok, len);
                }
                b'0'..=b'9' => self.number()?,
                b'"' => self.string()?,
                _ => self.symbol()?,
            }
        }
    }

    fn symbol(&mut self) -> Result<(), Diag> {
        let (a, b) = (self.at(0), self.at(1));
        let two = match (a, b) {
            (b'=', b'=') => Some(Tok::EqEq),
            (b'!', b'=') => Some(Tok::Ne),
            (b'<', b'=') => Some(Tok::Le),
            (b'>', b'=') => Some(Tok::Ge),
            (b'&', b'&') => Some(Tok::AndAnd),
            (b'|', b'|') => Some(Tok::OrOr),
            (b'+', b'=') => Some(Tok::PlusEq),
            (b'-', b'=') => Some(Tok::MinusEq),
            (b'*', b'=') => Some(Tok::StarEq),
            (b':', b':') => Some(Tok::ColonColon),
            (b'.', b'.') => Some(Tok::DotDot),
            (b'-', b'>') => Some(Tok::Arrow),
            (b'=', b'>') => Some(Tok::FatArrow),
            _ => None,
        };
        if let Some(tok) = two {
            self.push(tok, 2);
            return Ok(());
        }
        let one = match a {
            b'(' => Tok::LParen,
            b')' => Tok::RParen,
            b'{' => Tok::LBrace,
            b'}' => Tok::RBrace,
            b'[' => Tok::LBracket,
            b']' => Tok::RBracket,
            b'<' => Tok::Lt,
            b'>' => Tok::Gt,
            b'=' => Tok::Eq,
            b'+' => Tok::Plus,
            b'-' => Tok::Minus,
            b'*' => Tok::Star,
            b'/' => Tok::Slash,
            b'%' => Tok::Percent,
            b'!' => Tok::Bang,
            b'&' => Tok::Amp,
            b'|' => Tok::Pipe,
            b',' => Tok::Comma,
            b';' => Tok::Semi,
            b':' => Tok::Colon,
            b'.' => Tok::Dot,
            _ => {
                let c = self.text[self.i..].chars().next().unwrap_or('\u{FFFD}');
                let span = Span::new(self.i, self.i + c.len_utf8());
                return Err(match fullwidth(c) {
                    Some(ascii) => Diag::new(span, format!("`{c}` 是中文标点")).hint(format!("换成英文的 `{ascii}`")),
                    None if c == '\'' => Diag::new(span, "Wye 的字符串用双引号").hint("把 ' 换成 \""),
                    None if !c.is_ascii() => Diag::new(span, format!("代码里不能直接出现 `{c}`")).hint("名字只能用英文字母、数字和下划线；中文要写在字符串或注释里"),
                    None => Diag::new(span, format!("不认识的符号 `{}`", c.escape_default())),
                });
            }
        };
        self.push(one, 1);
        Ok(())
    }

    /// 整数：十进制可以带下划线和大小后缀（K、M、G，按 1024 进位）；0o 八进制、0x 十六进制、0b 二进制。
    fn number(&mut self) -> Result<(), Diag> {
        let start = self.i;
        let (radix, prefix) = match (self.at(0), self.at(1)) {
            (b'0', b'o') => (8, 2),
            (b'0', b'x') => (16, 2),
            (b'0', b'b') => (2, 2),
            _ => (10, 0),
        };
        let body = start + prefix;
        let len = self.bytes[body..].iter().take_while(|b| b.is_ascii_alphanumeric() || **b == b'_').count();
        let word = &self.text[body..body + len];
        let span = Span::new(start, body + len);
        let (digits, scale) = match word.as_bytes().last() {
            Some(b'K') if radix == 10 => (&word[..len - 1], 1u64 << 10),
            Some(b'M') if radix == 10 => (&word[..len - 1], 1 << 20),
            Some(b'G') if radix == 10 => (&word[..len - 1], 1 << 30),
            _ => (word, 1),
        };
        let clean: String = digits.chars().filter(|c| *c != '_').collect();
        if clean.is_empty() || !clean.chars().all(|c| c.is_digit(radix)) {
            let bad = digits.chars().find(|c| *c != '_' && !c.is_digit(radix));
            return Err(match bad {
                Some('k' | 'm' | 'g') if radix == 10 => Diag::new(span, format!("数字 `{}` 的后缀要大写", &self.text[start..body + len])).hint("大小后缀是大写的 K、M、G，比如 256K"),
                Some(c) => Diag::new(span, format!("数字里不能有 `{c}`")).hint("整数可以写成 20_000、256K、0o644、0x1f；数字和后面的名字之间要有空格或符号"),
                None => Diag::new(span, "这个数字没有写完"),
            });
        }
        if radix == 10 && clean.len() > 1 && clean.starts_with('0') {
            return Err(Diag::new(span, format!("`{clean}` 以 0 开头，看不出是十进制还是八进制")).hint(format!("八进制写成 0o{}，十进制就去掉开头的 0", clean.trim_start_matches('0'))));
        }
        let value = u64::from_str_radix(&clean, radix).ok().and_then(|v| v.checked_mul(scale)).ok_or_else(|| Diag::new(span, "这个数字太大了，超过了 64 位整数能表示的范围"))?;
        self.push(Tok::Int(value), span.end as usize - start);
        Ok(())
    }

    /// 一个字节：`b'x'`，就是一个整数（那个字符的 ASCII 码）。单引号里只能是一个看得见的 ASCII 字符或者空格，
    /// 转义只有 \n \r \t \0 \\ \'。按字节看文字的程序拿它比：`if line[i] == b':' { … }`。
    fn byte(&mut self) -> Result<(), Diag> {
        const HINT: &str = "写成 b'x' 这样：单引号里一个英文字符，比如 b':'、b' '、b'\\n'；别的字节直接写数字，比如 0x80";
        let start = self.i;
        let (value, len) = match (self.at(2), self.at(3)) {
            (b'\\', esc) => {
                let value = match esc {
                    b'n' => b'\n',
                    b'r' => b'\r',
                    b't' => b'\t',
                    b'0' => 0,
                    b'\\' => b'\\',
                    b'\'' => b'\'',
                    _ => return Err(Diag::new(Span::new(start + 2, (start + 4).min(self.bytes.len())), "字节里不认识的转义").hint("只有 \\n \\r \\t \\0 \\\\ \\'")),
                };
                (value, 4)
            }
            (b'\'', _) => return Err(Diag::new(Span::new(start, start + 3), "b'' 里面是空的").hint(HINT)),
            (c @ b' '..=b'~', _) => (c, 3),
            _ => return Err(Diag::new(Span::new(start, start + 2), "b' 后面要跟一个英文字符").hint(HINT)),
        };
        if self.at(len) != b'\'' {
            return Err(Diag::new(Span::new(start, start + len), "字节没有结束：右边少一个单引号").hint(HINT));
        }
        self.push(Tok::Int(u64::from(value)), len + 1);
        Ok(())
    }

    /// 字符串：双引号，不能跨行。转义只有 \n \r \t \0 \\ \" 和 \u{十六进制}。
    fn string(&mut self) -> Result<(), Diag> {
        let start = self.i;
        let mut value = String::new();
        let mut chars = self.text[start + 1..].char_indices();
        while let Some((off, c)) = chars.next() {
            let at = start + 1 + off;
            match c {
                '"' => {
                    self.push(Tok::Str(value), at + 1 - start);
                    return Ok(());
                }
                '\n' | '\r' => break,
                '\\' => {
                    let Some((_, esc)) = chars.next() else { break };
                    value.push(match esc {
                        'n' => '\n',
                        'r' => '\r',
                        't' => '\t',
                        '0' => '\0',
                        '\\' => '\\',
                        '"' => '"',
                        'u' => {
                            let rest = &self.text[at + 2..];
                            let parsed = rest.strip_prefix('{').and_then(|r| r.find('}').map(|end| (&r[..end], end + 2)));
                            let code = parsed.and_then(|(hex, len)| (!hex.is_empty() && hex.len() <= 6).then(|| u32::from_str_radix(hex, 16).ok().and_then(char::from_u32).map(|c| (c, len))).flatten());
                            let Some((c, len)) = code else {
                                return Err(Diag::new(Span::new(at, at + 2), "\\u 后面要跟花括号里的十六进制码点").hint("比如 \\u{4e2d}"));
                            };
                            for _ in 0..len {
                                chars.next();
                            }
                            c
                        }
                        other => return Err(Diag::new(Span::new(at, at + 1 + other.len_utf8()), format!("不认识的转义 `\\{other}`")).hint("只有 \\n \\r \\t \\0 \\\\ \\\" 和 \\u{…}")),
                    });
                }
                c if c.is_control() => return Err(Diag::new(Span::new(at, at + c.len_utf8()), "字符串里不能直接放控制字符").hint("制表符写成 \\t")),
                c => value.push(c),
            }
        }
        Err(Diag::new(Span::new(start, start + 1), "字符串没有结束").hint("字符串不能跨行；在同一行里补上右边的双引号"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn toks(text: &str) -> Vec<Tok> {
        lex(text).unwrap().into_iter().map(|t| t.tok).collect()
    }

    fn err(text: &str) -> Diag {
        lex(text).unwrap_err()
    }

    #[test]
    fn numbers_with_separators_sizes_and_radixes() {
        assert_eq!(toks("20_000 256K 1M 2G 0o644 0x1f 0b101 0"), [20_000, 256 << 10, 1 << 20, 2 << 30, 0o644, 0x1f, 5, 0].map(Tok::Int).into_iter().chain([Tok::Eof]).collect::<Vec<_>>());
        assert!(err("256k").msg.contains("后缀要大写"));
        assert!(err("0644").hint.unwrap().contains("0o644"), "C-style octal would silently mean something else");
        assert!(err("12abc").msg.contains("数字里不能有"));
        assert!(err("0o9").msg.contains("数字里不能有"));
        assert!(err("0x").msg.contains("没有写完"));
        assert!(err("99999999999999999999").msg.contains("太大"));
        assert!(err("99999999999G").msg.contains("太大"));
    }

    #[test]
    fn a_byte_is_an_integer() {
        assert_eq!(toks("b':' b' ' b'\\n' b'\\0' b'\\\\' b'\\'' b'~' b"), [Tok::Int(58), Tok::Int(32), Tok::Int(10), Tok::Int(0), Tok::Int(92), Tok::Int(39), Tok::Int(126), Tok::Ident("b".into()), Tok::Eof]);
        // 名字照旧可以以 b 开头。
        assert_eq!(toks("bytes b2"), [Tok::Ident("bytes".into()), Tok::Ident("b2".into()), Tok::Eof]);
        assert_eq!(err("b''").msg, "b'' 里面是空的");
        assert_eq!(err("b'ab'").msg, "字节没有结束：右边少一个单引号");
        assert_eq!(err("b'a").msg, "字节没有结束：右边少一个单引号");
        assert_eq!(err("b'\\x'").msg, "字节里不认识的转义");
        assert_eq!(err("b'中'").msg, "b' 后面要跟一个英文字符");
        assert_eq!(err("b'").msg, "b' 后面要跟一个英文字符");
        assert_eq!(err("b'\\").msg, "字节里不认识的转义");
    }

    #[test]
    fn strings_and_escapes() {
        assert_eq!(toks(r#""读不到文件" "a\n\t\"b\\" "\u{4e2d}x""#), [Tok::Str("读不到文件".into()), Tok::Str("a\n\t\"b\\".into()), Tok::Str("中x".into()), Tok::Eof]);
        assert_eq!(err("let x = \"abc\nlet").span, Span::new(8, 9), "points at the opening quote");
        assert!(err(r#""\q""#).msg.contains("不认识的转义"));
        assert!(err(r#""\u{110000}""#).msg.contains("\\u"));
        assert!(err("\"a\tb\"").msg.contains("控制字符"));
    }

    #[test]
    fn keywords_reserved_words_and_symbols() {
        assert_eq!(toks("check total _ _x while"), [Tok::Check, Tok::Ident("total".into()), Tok::Underscore, Tok::Ident("_x".into()), Tok::Reserved("while"), Tok::Eof]);
        assert_eq!(toks("a::b -> => == = .. . && & || | += // 注释 ，\n;"), [
            Tok::Ident("a".into()),
            Tok::ColonColon,
            Tok::Ident("b".into()),
            Tok::Arrow,
            Tok::FatArrow,
            Tok::EqEq,
            Tok::Eq,
            Tok::DotDot,
            Tok::Dot,
            Tok::AndAnd,
            Tok::Amp,
            Tok::OrOr,
            Tok::Pipe,
            Tok::PlusEq,
            Tok::Semi,
            Tok::Eof
        ]);
    }

    #[test]
    fn common_slips_get_a_specific_message() {
        let e = err("f(a，b)");
        assert_eq!((e.span, e.hint.as_deref()), (Span::new(3, 6), Some("换成英文的 `,`")));
        assert!(err("/* x */").msg.contains("/* */"));
        assert!(err("'a'").msg.contains("双引号"));
        assert!(err("let 名字 = 1").hint.unwrap().contains("英文字母"));
        assert!(err("a ^ b").msg.contains("不认识的符号"));
    }
}
