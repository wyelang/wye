//! 带括号的文字：核心表示印出来的样子。
//!
//! 和 `wye-syntax` 里印语法树用的是同一种写法，但代码各写各的：这个 crate 不依赖前端。

/// 括号树：要么是一个词，要么是一串子树。
pub enum S {
    Atom(String),
    List(Vec<S>),
}

impl S {
    pub fn atom(s: impl Into<String>) -> S {
        S::Atom(s.into())
    }

    /// `(head 子树 子树 …)`
    pub fn list(head: &str, rest: impl IntoIterator<Item = S>) -> S {
        S::List(std::iter::once(S::atom(head)).chain(rest).collect())
    }

    /// 一个带引号的字符串。
    pub fn quoted(s: &str) -> S {
        let mut out = String::from("\"");
        for c in s.chars() {
            match c {
                '"' => out += "\\\"",
                '\\' => out += "\\\\",
                '\n' => out += "\\n",
                '\r' => out += "\\r",
                '\t' => out += "\\t",
                '\0' => out += "\\0",
                c => out.push(c),
            }
        }
        S::atom(out + "\"")
    }

    /// 印成一行。
    pub fn compact(&self) -> String {
        match self {
            S::Atom(a) => a.clone(),
            S::List(items) => format!("({})", items.iter().map(S::compact).collect::<Vec<_>>().join(" ")),
        }
    }

    /// 印成多行：一行放得下（`width` 列以内）就放一行，放不下就每个子树另起一行并缩进。
    pub fn pretty(&self, width: usize) -> String {
        let mut out = String::new();
        self.write(&mut out, 0, width);
        out
    }

    fn write(&self, out: &mut String, indent: usize, width: usize) {
        let flat = self.compact();
        let S::List(items) = self else { return out.push_str(&flat) };
        if indent + flat.chars().count() <= width || items.len() < 2 {
            return out.push_str(&flat);
        }
        out.push('(');
        items[0].write(out, indent + 1, width);
        for item in &items[1..] {
            out.push('\n');
            out.push_str(&" ".repeat(indent + 2));
            item.write(out, indent + 2, width);
        }
        out.push(')');
    }
}
