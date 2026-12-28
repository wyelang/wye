//! 照着语法随机造程序。解释器的差分测试造检查，`wye-rust` 的造探针。

#[derive(Clone)]
pub struct Rng(pub u64);

impl Rng {
    pub fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0 >> 11) % n as u64) as usize
    }
    pub fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }
    fn pick<'a>(&mut self, items: &[&'a str]) -> &'a str {
        items[self.below(items.len())]
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum T {
    Int,
    Bool,
    Str,
    OptInt,
    OptStr,
    OptPair,
    Pair,
    Lines,
    Ports,
    Procs,
    Listener,
    Proc,
    /// 一个目录下的文件；其中一个；它的内容。
    Files,
    File,
    Content,
    /// 数组：成员是文字的，成员是整数的。最多几个各不相同，所以只从变量里拿，不拿两个去合。
    Strs,
    Nums,
    /// 程序自己定义的类型（[`OWN`]）：一个 enum，一个里面放着它的 struct，再套一层的 struct。
    Kind,
    Tok,
    Nest,
    /// 缓冲区（只在探针里）：成员是整数的、是文字的、是自己定义的那个 enum 的。它不是一个值，只从变量里拿。
    IntBuf,
    /// 成员是字节的：放进去、取出来的都是整数。
    ByteBuf,
    StrBuf,
    KindBuf,
}

#[derive(Clone)]
struct Var {
    name: String,
    ty: T,
    mutable: bool,
    used: bool,
    /// 从文件里解析出来的数，什么都可能：直接拿来算会被拒，所以少用。
    wild: bool,
}

/// 程序自己定义的一个函数：名字，各个参数的类型，交出来的类型，被调用过没有。
#[derive(Clone)]
struct Helper {
    name: String,
    params: Vec<T>,
    /// 收缓冲区的那几个参数（S26）最多放几个；别的参数这里是 0。
    caps: Vec<u32>,
    ret: T,
    called: bool,
    /// 契约里写了两个参数之间的关系的话，是第几个和第几个：调用的时候多半照着给。
    tied: Option<(usize, usize)>,
    /// 会调用自己的话：深度是第几个参数，写明的范围是多少。从外面调用的时候多半给这个范围里的一个数。
    depth: Option<(usize, i64, i64)>,
}

/// 能进出函数、能由探针交出来的类型，和它们的写法。
const DATA: [(T, &str); 10] = [(T::Int, "Int"), (T::Bool, "Bool"), (T::Str, "Str"), (T::OptInt, "Option<Int>"), (T::OptStr, "Option<Str>"), (T::OptPair, "Option<(Str, Str)>"), (T::Pair, "(Str, Int)"), (T::Kind, "Kind"), (T::Tok, "Tok"), (T::Nest, "Nest")];

/// 程序自己定义的类型：名字和定义。造出来的程序里提到了哪几个（连同它们里面用到的），就把哪几个的定义补上——
/// 写了不用是不许的。别的名字里都没有这几个词，所以看文字里有没有就够了。
pub const OWN: [(&str, &str); 3] = [
    ("Kind", "enum Kind { Nil, Num(Int), Name(Str), Both(Str, Int) } "),
    ("Tok", "struct Tok { kind: Kind, text: Str, at: Int } "),
    ("Nest", "struct Nest { tok: Tok, alt: Option<Kind>, on: Bool } "),
];

/// 这段文字用到了 [`OWN`] 里的哪几个：提到了的，和提到了的那几个的定义里用到的。
pub fn owned(text: &str) -> [bool; 3] {
    let nest = text.contains("Nest");
    let tok = nest || text.contains("Tok");
    [tok || text.contains("Kind"), tok, nest]
}

/// 这段文字自己提到了 [`OWN`] 里的哪几个：分到模块里以后，每个文件只引入它自己提到的。
#[allow(dead_code)]
pub fn named(text: &str) -> Vec<&'static str> {
    OWN.iter().map(|(name, _)| *name).filter(|name| text.contains(name)).collect()
}

/// 泛型函数。造程序的时候，调用它们的地方写成 `g_keep@3@(…)`：两个 `@` 中间是这一次的类型（[`DATA`] 里的第几个；
/// 两个类型参数的是 `3_5`）。造完以后，同一份文字出两种写法（[`Marked`]）：
/// 泛型的——去掉记号，前面放上泛型函数的定义；手写的——每个（函数，类型）各写一个普通函数，调用的地方换成它的名字。
/// 两种写法该是一回事。
///
/// 定义里 `#N` 是名字的后缀，`#G` 是类型参数表，`#T`、`#A`、`#B` 是类型，`#M` 是文字参数上的 ` max 1M`。
/// `g_cap`、`g_nth` 带契约：照着没有文字的类型用的时候，`max` 不算数。
/// 最后两个的类型参数写着 `: Eq`：函数里比这种值，只照 Int、Bool、Str 用。
const CARRIERS: [(&str, &str); 10] = [
    ("g_keep", "fn g_keep#N#G(x: #T) -> #T { x } "),
    ("g_pick", "fn g_pick#N#G(c: Bool, a: #T, b: #T) -> #T { if c { a } else { b } } "),
    // 泛型函数里调用别的泛型函数。
    ("g_both", "fn g_both#N#G(c: Bool, a: #T, b: #T) -> #T { g_pick#N(!c, g_keep#N(b), a) } "),
    ("g_or", "fn g_or#N#G(x: Option<#T>, d: #T) -> #T { match x { Some(v) => v, None => d } } "),
    ("g_some", "fn g_some#N#G(x: #T) -> Option<#T> { Some(x) } "),
    ("g_left", "fn g_left#N#G(a: #A, b: #B) -> #A { let _ = b; a } "),
    ("g_cap", "fn g_cap#N#G(x: #T#M) -> #T { x } "),
    ("g_nth", "fn g_nth#N#G(a: #T#M, b: #T#M, n: Int) -> #T requires n >= 0 && n <= 1 { if n == 0 { a } else { b } } "),
    ("g_same", "fn g_same#N#G(a: #T, b: #T) -> Bool { a == b } "),
    // 约束跟着传下去：这里自己不比，交给写着 `Eq` 的那一个。
    ("g_differ", "fn g_differ#N#G(a: #T, b: #T) -> Bool { !g_same#N(b, a) } "),
];

/// 泛型函数的类型参数表。
fn generics_of(name: &str) -> &'static str {
    match name {
        "g_left" => "<A, B>",
        "g_same" | "g_differ" => "<T: Eq>",
        _ => "<T>",
    }
}

/// 公理：只有探针能用。造探针的时候偶尔调用它们，用到了哪几条就在最后把那几条的声明补上（写了不用是不许的）。
/// 外面的那段代码由用探针的测试给（名字和这里的一样），两种执行的办法各给一份。
///
/// `x_liar` 是故意不守保证的：给它范围外面的数，它交出来的就在保证的范围外面——执行的一方要看得出来。
/// `x_half` 对参数有要求，`x_odd` 收的文字有上限：给得不对的调用，前端和几丁都该拒。
/// 后三条交出文字：`x_head` 是开头的一小截，`x_word` 是第几个词；`x_tall` 也是故意不守保证的——
/// 说最长 3 字节，交出来的却是收到的整段。
pub const AXIOMS: [(&str, &str); 8] = [
    ("x_len", "axiom fn x_len(t: Str max 1M) -> Int ensures result >= 0 && result <= 1000000 budget steps 7; "),
    ("x_min", "axiom fn x_min(a: Int, b: Int) -> Int ensures result <= a && result <= b budget steps 3; "),
    ("x_half", "axiom fn x_half(n: Int) -> Option<Int> requires n >= -1000000000 && n <= 1000000000 budget steps 5; "),
    ("x_odd", "axiom fn x_odd(n: Int, t: Str max 100) -> Bool budget steps 11; "),
    ("x_liar", "axiom fn x_liar(n: Int) -> Int ensures result >= 0 && result <= 9 budget steps 2; "),
    ("x_head", "axiom fn x_head(t: Str max 1M) -> Str max 4 budget steps 6; "),
    ("x_word", "axiom fn x_word(t: Str max 1M, n: Int) -> Option<Str> max 16 budget steps 9; "),
    ("x_tall", "axiom fn x_tall(t: Str max 100) -> Str max 3 budget steps 4; "),
];

/// 外面的那段代码，解释器用的一份。和 [`OUTSIDE_RUST`] 里的那几个函数一一对应，做的事一样。
/// `x_split`、`x_try`、`x_pair`、`x_name` 是手写的探针用的，造出来的程序不调用它们；`host_bits`、`url_host` 是样例 `examples/probes/` 里的 `allow_line.wye`、`proxy_pass_line.wye` 用的。
#[allow(dead_code)]
pub fn outside(name: &str, args: &[chitin_run::Datum]) -> Option<chitin_run::Datum> {
    use chitin_run::Datum;
    Some(match (name, args) {
        ("x_len", [Datum::Str(t)]) => Datum::Int(t.len() as i64),
        ("x_min", [Datum::Int(a), Datum::Int(b)]) => Datum::Int(*a.min(b)),
        ("x_half", [Datum::Int(n)]) => {
            if n % 2 == 0 {
                Datum::Some(Box::new(Datum::Int(n / 2)))
            } else {
                Datum::None
            }
        }
        ("x_odd", [Datum::Int(n), Datum::Str(t)]) => Datum::Bool((n ^ t.len() as i64) & 1 == 1),
        ("x_liar", [Datum::Int(n)]) => Datum::Int(*n),
        ("x_head", [Datum::Str(t)]) => Datum::Str(head(t).to_string()),
        ("x_word", [Datum::Str(t), Datum::Int(n)]) => match word(t, *n) {
            Some(w) => Datum::Some(Box::new(Datum::Str(w.to_string()))),
            None => Datum::None,
        },
        ("x_tall", [Datum::Str(t)]) => Datum::Str(t.clone()),
        ("x_pair", [Datum::Str(t)]) => match t.split_once('=') {
            Some((k, v)) if k.len() <= 8 && v.len() <= 8 => Datum::Ok(Box::new(Datum::Tuple(vec![Datum::Str(k.to_string()), Datum::Str(v.to_string())]))),
            Some(_) => Datum::Err(Box::new(Datum::Int(1))),
            None => Datum::Err(Box::new(Datum::Int(0))),
        },
        ("x_name", [Datum::Int(n)]) => Datum::Str(if n % 2 == 0 { "even" } else { "odd" }.to_string()),
        ("x_split", [Datum::Int(n)]) => Datum::Tuple(vec![Datum::Int(n / 2), Datum::Bool(n % 2 != 0)]),
        ("x_try", [Datum::Int(n)]) if *n >= 0 => Datum::Ok(Box::new(Datum::Int(*n))),
        ("x_try", [Datum::Int(n)]) => Datum::Err(Box::new(Datum::Bool(n % 2 == 0))),
        ("host_bits", [Datum::Str(net)]) => Datum::Int(host_bits(net)),
        ("url_host", [Datum::Str(url)]) => match url_host(url) {
            Some(host) => Datum::Some(Box::new(Datum::Str(host.to_string()))),
            None => Datum::None,
        },
        _ => return None,
    })
}

/// 开头的一小截：最多 4 字节，停在字符的边界上。
#[allow(dead_code)]
fn head(t: &str) -> &str {
    let mut end = t.len().min(4);
    while !t.is_char_boundary(end) {
        end -= 1;
    }
    &t[..end]
}

/// 用空格隔开的第 `n` 个词（从 0 数，空的不算）；没有、或者比 16 字节长，就没有。
#[allow(dead_code)]
fn word(t: &str, n: i64) -> Option<&str> {
    let n = usize::try_from(n).ok()?;
    t.split(' ').filter(|w| !w.is_empty()).nth(n).filter(|w| w.len() <= 16)
}

/// 一个 IPv4 网段的主机位有几位：`203.0.113.0/24` 是 8，单独一个地址是 0，认不出来的是 -1。只看斜杠后面的数，够测试用。
#[allow(dead_code)]
pub fn host_bits(net: &str) -> i64 {
    match net.rsplit_once('/') {
        Some((addr, n)) => match n.parse::<i64>() {
            Ok(n) if (0..=32).contains(&n) && !addr.is_empty() => 32 - n,
            _ => -1,
        },
        None if net.is_empty() => -1,
        None => 0,
    }
}

/// 网址里的主机那一段：`http://名字@主机:8080/x` 是“主机”那一段，IPv6 地址连方括号一起。没有、或者比 255 字节长，就没有。
#[allow(dead_code)]
pub fn url_host(url: &str) -> Option<&str> {
    let rest = url.split_once("://")?.1;
    let authority = rest.split(['/', '?', '#']).next()?;
    let host = authority.rsplit_once('@').map_or(authority, |(_, host)| host);
    let host = if host.starts_with('[') { &host[..=host.find(']')?] } else { host.split(':').next()? };
    (!host.is_empty() && host.len() <= 255).then_some(host)
}

/// 外面的那段代码，生成的 Rust 用的一份。
#[allow(dead_code)]
pub const OUTSIDE_RUST: &str = r#"
mod axioms {
    pub fn x_len(t: &str) -> i64 { t.len() as i64 }
    pub fn x_min(a: i64, b: i64) -> i64 { a.min(b) }
    pub fn x_half(n: i64) -> Option<i64> { if n % 2 == 0 { Some(n / 2) } else { None } }
    pub fn x_odd(n: i64, t: &str) -> bool { (n ^ t.len() as i64) & 1 == 1 }
    pub fn x_liar(n: i64) -> i64 { n }
    pub fn x_head<'a>(t: &'a str) -> &'a str { let mut end = t.len().min(4); while !t.is_char_boundary(end) { end -= 1; } &t[..end] }
    pub fn x_word<'a>(t: &'a str, n: i64) -> Option<&'a str> { let n = usize::try_from(n).ok()?; t.split(' ').filter(|w| !w.is_empty()).nth(n).filter(|w| w.len() <= 16) }
    pub fn x_tall<'a>(t: &'a str) -> &'a str { t }
    pub fn x_pair<'a>(t: &'a str) -> Result<(&'a str, &'a str), i64> { match t.split_once('=') { Some((k, v)) if k.len() <= 8 && v.len() <= 8 => Ok((k, v)), Some(_) => Err(1), None => Err(0) } }
    pub fn x_name(n: i64) -> &'static str { if n % 2 == 0 { "even" } else { "odd" } }
    pub fn x_split(n: i64) -> (i64, bool) { (n / 2, n % 2 != 0) }
    pub fn x_try(n: i64) -> Result<i64, bool> { if n >= 0 { Ok(n) } else { Err(n % 2 == 0) } }
    pub fn host_bits(net: &str) -> i64 {
        match net.rsplit_once('/') {
            Some((addr, n)) => match n.parse::<i64>() {
                Ok(n) if (0..=32).contains(&n) && !addr.is_empty() => 32 - n,
                _ => -1,
            },
            None if net.is_empty() => -1,
            None => 0,
        }
    }
    pub fn url_host<'a>(url: &'a str) -> Option<&'a str> {
        let rest = url.split_once("://")?.1;
        let authority = rest.split(['/', '?', '#']).next()?;
        let host = authority.rsplit_once('@').map_or(authority, |(_, host)| host);
        let host = if host.starts_with('[') { &host[..=host.find(']')?] } else { host.split(':').next()? };
        (!host.is_empty() && host.len() <= 255).then_some(host)
    }
}
"#;

/// 造出来的程序，调用泛型函数的地方还带着记号。
pub struct Marked {
    text: String,
    /// 泛型函数的定义放在最前面还是最后面。
    front: bool,
    /// 程序自己定义的类型：定义放在最前面还是最后面，是不是倒着排（用到别的类型的排在被用到的前面）。
    own: (bool, bool),
}

impl Marked {
    /// 用到了哪些（泛型函数，类型），不重复。
    ///
    /// 先后照的是类型检查出各份的先后：一次调用是在它的参数都查完以后才算数的，所以按各次调用的闭括号排；
    /// `g_both`、`g_differ` 里面用到的那几个，等程序里写出来的调用都过完了才出，排在最后。
    /// 手写的那种写法照这个先后把函数一个个写出来，两种写法打出来的包才能一个字节不差。
    fn used(&self) -> Vec<(usize, String)> {
        let (text, bytes) = (self.text.as_str(), self.text.as_bytes());
        // 每次调用：闭括号在哪里，是第几个泛型函数，这一次的类型。
        let mut calls: Vec<(usize, usize, &str)> = Vec::new();
        let mut from = 0;
        while let Some(at) = text[from..].find('@').map(|i| i + from) {
            let Some(end) = text[at + 1..].find('@').map(|i| i + at + 1) else { break };
            if let Some(k) = CARRIERS.iter().position(|(name, _)| text[..at].ends_with(name)) {
                let (mut depth, mut quoted, mut close) = (0, false, end + 1);
                for (i, b) in bytes.iter().enumerate().skip(end + 1) {
                    match b {
                        b'"' => quoted = !quoted,
                        b'(' if !quoted => depth += 1,
                        b')' if !quoted => {
                            depth -= 1;
                            if depth == 0 {
                                close = i;
                                break;
                            }
                        }
                        _ => {}
                    }
                }
                calls.push((close, k, &text[at + 1..end]));
            }
            from = end + 1;
        }
        calls.sort();
        let mut out: Vec<(usize, String)> = Vec::new();
        for (_, k, tag) in calls {
            if !out.iter().any(|(j, t)| *j == k && t == tag) {
                out.push((k, tag.to_string()));
            }
        }
        for (k, tag) in out.clone() {
            // `g_both` 的函数体里先算 `g_keep(b)`，再调用 `g_pick`；`g_differ` 的函数体里调用 `g_same`。
            let inside: &[usize] = match CARRIERS[k].0 {
                "g_both" => &[0, 1],
                "g_differ" => &[8],
                _ => &[],
            };
            for &inner in inside {
                if !out.iter().any(|(j, t)| *j == inner && *t == tag) {
                    out.push((inner, tag.clone()));
                }
            }
        }
        out
    }

    /// 去掉记号的正文。`by_hand` 是说调用的地方换成手写的那个函数的名字。
    fn body(&self, by_hand: bool) -> String {
        let mut out = String::new();
        let mut rest = self.text.as_str();
        while let Some(at) = rest.find('@') {
            let (before, after) = rest.split_at(at);
            let Some(end) = after[1..].find('@') else { break };
            out += before;
            if by_hand {
                out += &format!("_{}", &after[1..1 + end]);
            }
            rest = &after[end + 2..];
        }
        out + rest
    }

    /// 泛型函数的定义：用到了哪几个就放哪几个（写了不用是不许的）。
    pub fn carriers(&self) -> String {
        let used = self.used();
        let all = CARRIERS.iter().enumerate().filter(|(k, _)| used.iter().any(|(j, _)| j == k));
        all.map(|(_, (name, text))| text.replace("#N", "").replace("#G", generics_of(name)).replace("#T", "T").replace("#A", "A").replace("#B", "B").replace("#M", " max 1M")).collect()
    }

    /// 用到的泛型函数的名字。
    pub fn names(&self) -> Vec<&'static str> {
        let used = self.used();
        CARRIERS.iter().enumerate().filter(|(k, _)| used.iter().any(|(j, _)| j == k)).map(|(_, (name, _))| *name).collect()
    }

    fn whole(&self, carriers: String, by_hand: bool) -> String {
        let text = if self.front { format!("{carriers}{}", self.body(by_hand)) } else { format!("{} {carriers}", self.body(by_hand)) };
        let defs = self.types();
        if self.own.0 { format!("{defs}{text}") } else { format!("{text} {defs}") }
    }

    /// 用到的类型的定义。
    pub fn types(&self) -> String {
        let mut defs: Vec<&str> = OWN.iter().zip(owned(&self.text)).filter(|(_, used)| *used).map(|((_, def), _)| *def).collect();
        if self.own.1 {
            defs.reverse();
        }
        defs.concat()
    }

    /// 泛型的写法。
    pub fn generic(&self) -> String {
        self.whole(self.carriers(), false)
    }

    /// 手写的写法：每个（函数，类型）一个普通函数。没有用到泛型函数的时候，两种写法一字不差。
    #[allow(dead_code)]
    pub fn by_hand(&self) -> String {
        let text = |tag: &str, which: usize| DATA[tag.split('_').nth(which).and_then(|n| n.parse::<usize>().ok()).unwrap_or(0)];
        // 同一个泛型函数的各份挨在一起，放在泛型的那种写法里它的定义所在的位置上。
        let mut used = self.used();
        used.sort_by_key(|(k, _)| *k);
        let made = used.into_iter().map(|(k, tag)| {
            let (t, b) = (text(&tag, 0), text(&tag, 1));
            let max = if matches!(t.0, T::Str | T::OptStr | T::OptPair | T::Pair | T::Kind | T::Tok | T::Nest) { " max 1M" } else { "" };
            CARRIERS[k].1.replace("#N", &format!("_{tag}")).replace("#G", "").replace("#T", t.1).replace("#A", t.1).replace("#B", b.1).replace("#M", max)
        });
        self.whole(made.collect(), true)
    }

    /// 有没有用到泛型函数。
    #[allow(dead_code)]
    pub fn any(&self) -> bool {
        self.text.contains('@')
    }
}

/// 手写的用了缓冲区的探针（S24）：每种用法至少一次。写成 Rust 的那条路和直接出机器码的那条路都拿它们和解释器比。
#[allow(dead_code)]
pub const BUFFERS: &[&str] = &[
    // 整数的缓冲区：一个一个加、问长度、按下标取、就地倒过来（两个成员对换，靠的是 `n` 就是它的长度这条关系）。
    r#"probe grown(p: Str max 80) -> (Int, Int, Int, Option<Int>) budget steps 1 total { let mut xs: [Int; max 8] = []; for part in p.split(",") { let n = match part.trim().parse_int() { Some(n) if n > -1000 && n < 1000 => n, _ => -1 }; if xs.len() >= 8 { break; } xs.push(n); } let n = xs.len(); for i in 0..n { let j = n - 1 - i; if j <= i { break; } let a = xs[i]; xs[i] = xs[j]; xs[j] = a; } let first = if xs.len() > 0 { Some(xs[0]) } else { None }; let mut sum = 0; for i in 0..xs.len() { let v = xs[i]; if v > -1000 && v < 1000 { sum += v; } } (xs.len(), sum, n, first) }"#,
    // 成员是自己定义的类型（五个字宽）；缓冲区在函数里，函数调用两次，每次都是新的；判断一次、两支里各加一个；
    // 要加的值里问了它自己的长度；循环体里声明的缓冲区每一圈都是空的；成员是元组套 Option。
    r#"struct Entry { key: Str, value: Str, at: Int }
       fn last_key(line: Str) -> Str { let mut seen: [Entry; max 4] = []; for part in line.split(";") { if seen.len() >= 4 { break; } match part.split_once("=") { Some((k, v)) => { seen.push(Entry { key: k.trim(), value: v, at: seen.len() }); } None => { seen.push(Entry { key: part, value: "", at: -1 }); } } } if seen.len() < 1 { return ""; } let e = seen[seen.len() - 1]; if e.at < 0 { e.value } else { e.key } }
       probe drafts(p: Str max 80) -> (Str, Str, Int) budget steps 1 total { let mut total = 0; for line in p.lines() { let mut marks: [(Bool, Option<Str>); max 3] = []; marks.push((line.is_empty(), None)); if line.len() > 2 { marks.push((true, Some(line))); } total += marks.len(); let (flag, _) = marks[0]; if flag { total += 10; } } (last_key(p), last_key(p.trim()), total) }"#,
    // 两个缓冲区，成员是 Option、是 Result；提前交出结果；改其中一个成员。
    r#"probe ledgers(p: Str max 60) -> (Int, Option<Str>, Result<Int, Str>) budget steps 1 total { let mut names: [Option<Str>; max 5] = []; let mut codes: [Result<Int, Str>; max 5] = []; for w in p.split(" ") { if names.len() >= 5 || codes.len() >= 5 { break; } names.push(if w.is_empty() { None } else { Some(w) }); match w.parse_int() { Some(n) => { codes.push(Ok(n)); } None => { codes.push(Err(w)); } } } if names.len() < 2 || codes.len() < 2 { return (names.len(), None, Err("短")); } names[0] = names[1]; codes[1] = Err("改过"); (names.len() + codes.len(), names[0], codes[0]) }"#,
];

/// 这个程序里有没有收缓冲区的函数（S26）。
#[allow(dead_code)]
pub fn lends(program: &wye_core::ir::Program) -> bool {
    program.funcs.iter().any(|f| f.contract.as_ref().is_some_and(|c| c.needs.contains(&wye_core::ir::Need::Buffer)))
}

/// 这个探针往外面给的缓冲区里写不写字节（S26）。
#[allow(dead_code)]
pub fn writes_bytes(program: &wye_core::ir::Program) -> bool {
    program.out_ids().any(|id| program.buffer(id).is_some_and(|(item, _)| *item == wye_core::ty::Ty::Byte))
}

/// 手写的把缓冲区借给函数（S26）：每种情况至少一次。解释器、写成 Rust 的那条路、直接出机器码的那条路都拿它们互相比。
#[allow(dead_code)]
pub const LENT: &[&str] = &[
    // 往里加、改成员、问长度；借来的再借给别的函数；加不进去的时候说一声。
    r#"fn add(xs: &mut [Int; max 6], n: Int) -> Bool { if xs.len() >= 6 { return false; } xs.push(n); true }
       fn twice(xs: &mut [Int; max 6], n: Int) -> Bool requires n >= 0 && n <= 100 { let a = add(&mut xs, n); let b = add(&mut xs, n + 1); a && b }
       fn bump(xs: &mut [Int; max 6], at: Int) -> Int { if at < 0 || at >= xs.len() { return -1; } let old = xs[at]; xs[at] = at * 100; old }
       fn sum(xs: &mut [Int; max 6]) -> Int { let mut total = 0; for i in 0..6 { if i < xs.len() { let n = xs[i]; if n > -1000 && n < 1000 { total += n; } } } total }
       probe lends(p: Str max 40) -> (Int, Int, Int, Bool) budget steps 1 total { let mut xs: [Int; max 6] = []; let mut full = false; for w in p.split(",") { let n = w.len(); if n < 100 && !twice(&mut xs, n) { full = true; break; } } (xs.len(), bump(&mut xs, 1), sum(&mut xs), full) }"#,
    // 参数一个一个算，借出去的那个在前在后都一样：给出去的长度是变长以前的还是以后的，看写的先后。
    r#"fn put(xs: &mut [Int; max 9], n: Int) -> Int ensures result >= 0 && result <= 9 { if xs.len() < 9 { xs.push(n); } xs.len() }
       fn tag(n: Int, xs: &mut [Int; max 9], m: Int) -> Int requires n >= 0 && n <= 9 && m >= 0 && m <= 9 { if xs.len() < 9 { xs.push(n * 10 + m); } n }
       probe orders(p: Str max 40) -> ((Int, Int, Int), (Int, Int, Int)) budget steps 1 total {
           let mut xs: [Int; max 9] = [];
           if p.is_empty() { let _ = put(&mut xs, 5); }
           let a = put(&mut xs, xs.len());
           let b = put(&mut xs, put(&mut xs, 7));
           let c = tag(xs.len(), &mut xs, put(&mut xs, xs.len()));
           if xs.len() < 6 { return ((a, b, c), (xs.len(), 0, 0)); }
           ((a, b, c), (xs[3], xs[4], xs[5]))
       }"#,
    // 下标、要改成的值里面又借出去一回：先算下标、再算值，最后才动手。
    r#"fn grow(xs: &mut [Int; max 5], n: Int) -> Int ensures result >= 0 && result <= 1 { if xs.len() < 5 { xs.push(n); return 1; } 0 }
       probe inside(p: Str max 40) -> (Int, Int, Int, Int) budget steps 1 total {
           let mut xs: [Int; max 5] = [];
           xs.push(p.len());
           xs.push(20);
           let i = grow(&mut xs, 30);
           let a = xs[i];
           xs[i] = 1000 + grow(&mut xs, 50);
           let n = xs.len() - 1;
           xs[n] = if grow(&mut xs, 60) > 0 { 7 } else { 8 };
           (a, xs[0], xs[1], xs.len())
       }"#,
    // 一次借两个；成员里有文字、有自己定义的类型；交回来的文字是从缓冲区里取的。
    r#"struct Item { name: Str, at: Int } enum Mark { Skip, Keep(Int, Str) }
       fn note(items: &mut [Item; max 4], marks: &mut [Mark; max 3], w: Str max 60) -> Option<Str> {
           if w.is_empty() { if marks.len() < 3 { marks.push(Mark::Skip); } return None; }
           if items.len() >= 4 { return Some(items[0].name); }
           items.push(Item { name: w, at: marks.len() });
           if marks.len() < 3 { marks.push(Mark::Keep(items.len(), w)); }
           let n = items.len();
           if n > 0 { Some(items[n - 1].name) } else { None }
       }
       fn last(marks: &mut [Mark; max 3]) -> Str { let n = marks.len(); if n < 1 { return "没有"; } match marks[n - 1] { Mark::Skip => "空的", Mark::Keep(_, w) => w } }
       probe notes(p: Str max 60) -> (Option<Str>, Str, Int, Int) budget steps 1 total { let mut items: [Item; max 4] = []; let mut marks: [Mark; max 3] = []; let mut got: Option<Str> = None; for w in p.split(" ") { got = note(&mut items, &mut marks, w.trim()); } (got, last(&mut marks), items.len(), marks.len()) }"#,
    // 从循环里、从 match 里提前离开；借在条件里；出了函数，加进去的还在。
    r#"fn fill(xs: &mut [Int; max 8], text: Str max 40) -> Result<Int, Str> { for w in text.split(",") { if xs.len() >= 8 { return Err(w); } match w.trim().parse_int() { Some(0) => { break; } Some(n) => { xs.push(n); } None if w.is_empty() => { continue; } None => { return Err(w); } } } Ok(xs.len()) }
       probe fills(p: Str max 40) -> (Result<Int, Str>, Int, Int) budget steps 1 total { let mut xs: [Int; max 8] = []; let r = fill(&mut xs, p); let n = xs.len(); if n > 0 && match fill(&mut xs, "5,6") { Ok(k) => k > 3, Err(_) => false } { return (r, n, xs[n - 1]); } (r, n, xs.len()) }"#,
    // 调用自己的函数一路借着同一个缓冲区：里面那几层加进去的，外面都看得见；次数用完的那几次什么也不加。
    r#"fn walk(out: &mut [Int; max 12], n: Int, depth: Int) -> Int requires n >= 0 && n <= 1000 && depth >= 0 && depth <= 5 decreases depth calls 9 else -7 {
           if out.len() < 12 { out.push(n * 10 + depth); }
           if depth <= 0 || n >= 990 { return out.len(); }
           let left = walk(&mut out, n + 1, depth - 1);
           let right = walk(&mut out, n + 2, depth - 1);
           if out.len() < 12 { out.push(left); }
           right
       }
       probe walks(p: Str max 40) -> (Int, Int, Int, Int) budget steps 1 total { let mut out: [Int; max 12] = []; let r = walk(&mut out, p.len(), 5); let mut mix = 0; for i in 0..12 { if i < out.len() { let n = out[i]; if n > -100000 && n < 100000 && mix < 100000000 && mix > -100000000 { mix = mix * 3 + n; } } } (r, out.len(), mix, if out.len() > 6 { out[6] } else { 0 }) }"#,
    // 调用自己的函数把**自己的**缓冲区借给自己的下一层：每一层各有一个，里面那一层改的是外面那一层的那个，自己的又是新的。
    r#"fn nest(got: &mut [Int; max 3], n: Int, depth: Int) -> Int requires n >= 0 && n <= 100 && depth >= 0 && depth <= 4 decreases depth calls 6 else -1 {
           let mut own: [Int; max 3] = [];
           own.push(n);
           if got.len() < 3 { got.push(n + depth); }
           if depth <= 0 { return got.len(); }
           let inner = nest(&mut own, n, depth - 1);
           if own[0] != n || inner > 3 { return -50; }
           let mut total = 0;
           for i in 0..3 { if i < own.len() { let k = own[i]; if k >= 0 && k <= 200 { total += k; } } }
           if got.len() < 3 { got.push(total); }
           let again = nest(&mut got, n, depth - 1);
           if again < -1 || again > 3 { return -60; }
           total + again
       }
       probe nests(p: Str max 40) -> (Int, Int, Int) budget steps 1 total { let mut top: [Int; max 3] = []; let r = nest(&mut top, p.len(), 4); (r, top.len(), if top.len() > 1 { top[1] } else { -9 }) }"#,
    // 自己的和借来的在同一次调用里换着给：两层之间左右对调。
    r#"fn swap(a: &mut [Int; max 4], b: &mut [Int; max 4], depth: Int) -> Int requires depth >= 0 && depth <= 5 decreases depth calls 6 else 0 {
           if a.len() < 4 { a.push(depth); }
           if depth <= 0 { return b.len(); }
           let mut c: [Int; max 4] = [];
           if depth == 3 { c.push(77); let k = swap(&mut c, &mut a, depth - 1); if c.len() < 2 { return -1; } if b.len() < 4 { b.push(c[1]); } return k; }
           swap(&mut b, &mut a, depth - 1)
       }
       probe swaps(p: Str max 40) -> ((Int, Int, Int), (Int, Int)) budget steps 1 total { let mut x: [Int; max 4] = []; let mut y: [Int; max 4] = []; if p.len() > 3 { y.push(p.len()); } let r = swap(&mut x, &mut y, 5); ((r, x.len(), y.len()), (if x.len() > 0 { x[x.len() - 1] } else { -1 }, if y.len() > 0 { y[y.len() - 1] } else { -1 })) }"#,
];

/// 手写的往外面给的缓冲区里写（S26）：每种情况至少一次。结果和写出去的东西，三条路都要一样。
#[allow(dead_code)]
pub const OUTS: &[&str] = &[
    // 自己的字节缓冲区（个数不是 8 的倍数）、外面给的字节缓冲区：加、改、取、借给函数、倒着抄出去。0 和 255 都放过。
    r#"fn copy(from: &mut [Byte; max 13], to: &mut [Byte; max 21]) -> Int { let n = from.len(); let mut done = 0; for i in 0..n { let at = n - 1 - i; if at >= 0 && at < from.len() && to.len() < 21 { to.push(from[at]); done += 1; } } done }
       probe flips(p: Str max 40, out: &mut [Byte; max 21]) -> (Int, Int, Int) budget steps 1 total {
           let mut own: [Byte; max 13] = [];
           for i in 0..p.len() { if own.len() >= 13 { break; } own.push(p[i]); }
           if own.len() > 2 { own[1] = 255; own[0] = 0; own[2] = (own[1] - own[0]) & 255; }
           let a = copy(&mut own, &mut out);
           let b = copy(&mut own, &mut out);
           if out.len() > 7 { out[7] = b'!'; out[6] = (out[7] + 1) & 0x7f; }
           (a, b, if out.len() > 0 { out[out.len() - 1] * 1000 } else { -1 })
       }"#,
    // 两个往外写的，一个是自己定义的类型、里面有文字，一个是整数；写了一半才说不行的那种也有。
    r#"struct Pair { key: Str, value: Option<Str> }
       probe tables_out(p: Str max 60, pairs: &mut [Pair; max 5], at: &mut [Int; max 3]) -> Result<Int, Str> budget steps 1 total {
           for part in p.split(",") {
               if part.is_empty() { if at.len() < 3 { at.push(pairs.len()); } continue; }
               if pairs.len() >= 5 { return Err(part); }
               pairs.push(match part.split_once("=") { Some((k, v)) => Pair { key: k.trim(), value: Some(v) }, None => Pair { key: part, value: None } });
           }
           if at.len() > 0 && pairs.len() > 0 { pairs[0] = Pair { key: "头一个", value: Some(pairs[0].key) }; at[0] = -5; }
           Ok(pairs.len() * 10 + at.len())
       }"#,
    // 调用自己的函数一路往外写；它自己的字节缓冲区借给它的下一层。
    r#"fn deep(out: &mut [Byte; max 50], over: &mut [Byte; max 9], n: Int, depth: Int) -> Int requires n >= 0 && n <= 40 && depth >= 0 && depth <= 4 decreases depth calls 12 else -1 {
           let mut own: [Byte; max 9] = [];
           own.push(b'a' + depth);
           own.push(n);
           if out.len() < 50 { out.push(b'0' + depth); }
           if over.len() < 9 { over.push(n + depth); }
           if depth <= 0 { return over.len(); }
           let k = deep(&mut out, &mut own, n, depth - 1);
           for i in 0..9 { if i < own.len() && out.len() < 50 { out.push(own[i]); } }
           if n % 2 == 1 { let _ = deep(&mut out, &mut over, n, depth - 1); }
           k
       }
       probe deeps(p: Str max 40, out: &mut [Byte; max 50]) -> (Int, Int) budget steps 1 total { let mut top: [Byte; max 9] = []; let k = deep(&mut out, &mut top, p.len(), 4); (k, top.len()) }"#,
    // 什么都没写、一次写满、成员是一个字也不到的一个字节。
    r#"probe one_byte(p: Str max 40, out: &mut [Byte; max 1], flags: &mut [Bool; max 9]) -> Bool budget steps 1 total { for w in p.split(" ") { if flags.len() < 9 { flags.push(w.is_empty()); } } if p.len() > 3 && out.len() < 1 { out.push(p[3]); } out.len() == 1 }"#,
];

/// 手写的调用自己的函数（S25）：每种情况至少一次。解释器、写成 Rust 的那条路、直接出机器码的那条路都拿它们互相比。
#[allow(dead_code)]
pub const RECURSIVE: &[&str] = &[
    // 交出的值写到一半的时候调用自己（元组的第二个成员）：这一层已经写进去的那一半，里面那一层回来以后还得在。同一个探针里从外面调用两回，次数各给各的。
    r#"fn pair(n: Int, depth: Int) -> (Int, Int) requires n >= 0 && n <= 100 && depth >= 0 && depth <= 9 decreases depth calls 30 else (-1, -1) {
           if depth <= 0 || n >= 100 { return (n, 0); }
           (n, match pair(n + 1, depth - 1) { (a, b) => if a > 1000 || a < 0 || b > 1000 || b < 0 { 0 } else { a + b } })
       }
       probe pairs(p: Str max 40) -> ((Int, Int), (Int, Int)) budget steps 1 total { (pair(p.len(), 9), pair(0, 3)) }"#,
    // 循环里调用自己：走到一半的那一串、累加的数，里面那一层回来以后接着用。次数不够用：用完了以后的那些调用交出的是写明的 -1。
    r#"fn tree(text: Str max 64, depth: Int) -> Int requires depth >= 0 && depth <= 6 decreases depth calls 50 else -1 {
           if depth <= 0 { return 1; }
           let mut total = 0;
           for part in text.split(",") {
               let n = tree(part.trim(), depth - 1);
               if n > 0 && n < 1000 { total += n; }
           }
           total
       }
       probe trees(p: Str max 64) -> (Int, Int) budget steps 1 total { (tree(p, 6), tree(p, 2)) }"#,
    // 收文字、交文字；次数只有三遍；用完了交出的是写在程序里的文字。
    r#"fn pick(text: Str max 40, depth: Int) -> Str requires depth >= 0 && depth <= 5 decreases depth calls 3 else "完" {
           if depth <= 0 { return text; }
           match text.split_once(",") { Some((a, b)) => if a.is_empty() { pick(b, depth - 1) } else { a }, None => "" }
       }
       probe picks(p: Str max 40) -> (Str, Str) budget steps 1 total { (pick(p, 5), pick(p.trim(), 1)) }"#,
    // 函数里有缓冲区：每一层各是各的，里面那一层回来以后这一层的还是原来那几个成员。
    r#"fn kept(text: Str max 40, depth: Int) -> Int requires depth >= 0 && depth <= 4 decreases depth calls 5 else 7 {
           let mut xs: [Int; max 4] = [];
           xs.push(depth);
           xs.push(text.len());
           if depth <= 0 { return xs.len(); }
           let inner = kept(text.trim(), depth - 1);
           xs.push(3);
           if inner < 0 || inner > 1000 { return xs.len(); }
           let a = xs[0];
           let b = xs[1];
           if a != depth || b != text.len() { return -1; }
           inner + depth * 10 + xs.len()
       }
       probe keeps(p: Str max 40) -> Int budget steps 1 total { kept(p, 4) }"#,
    // 两个调用自己的函数，一个里面调用另一个（直接的，和隔着一个普通函数的）；深度的下限不是 0；带着 ensures 的那个，调用自己交回来的数照保证的范围用。
    r#"fn inner(n: Int, depth: Int) -> Int requires n >= 0 && n <= 50 && depth >= 0 && depth <= 3 ensures result >= 0 && result <= 200 decreases depth calls 8 else 200 {
           if depth <= 0 { return n; }
           let got = inner(n, depth - 1);
           if got > 100 { return 100; }
           got + 1
       }
       fn helper(n: Int) -> Int { if n < 0 || n > 50 { 0 } else { inner(n, 2) } }
       fn outer(text: Str max 40, depth: Int) -> Int requires depth >= 1 && depth <= 4 decreases depth calls 8 else -5 {
           let here = helper(text.len()) + inner(1, 3);
           if depth <= 1 { return here; }
           let rest = outer(text.trim(), depth - 1);
           if rest < -5 || rest > 1000 { return here; }
           here + rest
       }
       probe both(p: Str max 40) -> (Int, Int) budget steps 1 total { (outer(p, 4), helper(p.len())) }"#,
    // 一条道走到底，最里面那一层把一串值收进数组：栈用得最深的就是这一条路，说好的上限正好用完。
    r#"fn down(text: Str max 40, depth: Int) -> Int requires depth >= 0 && depth <= 9 decreases depth calls 10 else 0 {
           if depth <= 0 { return match text.split(",").collect(max: 4) { Some(xs) => xs.len(), None => 9 }; }
           down(text, depth - 1)
       }
       probe deep(p: Str max 40) -> Int budget steps 1 total { down(p, 9) }"#,
];

pub const FILES: [&str; 3] = ["/etc/a", "/etc/b", "/etc/c"];
pub const DIR: &str = "/etc/d/";

/// 造一个程序。保证语法、类型、权限都对；预算那一层可能会拒（算术可能溢出、圈数没有上界、契约里的关系守不住）。
#[derive(Clone)]
pub struct Gen {
    rng: Rng,
    /// 正在造的函数保证了结果和参数的关系的话，多半守得住的几种交法。
    answers: Vec<String>,
    /// 造的是探针的话，它交出来的是什么。
    probe: Option<T>,
    /// 造的是探针（连同它的函数）：可以调用公理。
    outside: bool,
    /// 已经造好的函数：后面的代码可以调用它们。
    helpers: Vec<Helper>,
    vars: Vec<Var>,
    count: usize,
    loops: u32,
    reads: [bool; 3],
    stats: [bool; 3],
    dir: bool,
    ports: bool,
    procs: bool,
    /// 造的是修复的话：它给的是修复的结论，程序体里（不在循环里、不在函数里）对这几个文件各动一次手。
    fix: bool,
    /// 对第 i 个文件动没动手；动了的话，是不是去掉 SUID、SGID 位（不是就是去掉“其他用户可写”）。
    acts: [Option<bool>; 3],
    /// 手里还没有交代的回执，按拿到的先后。后面每一处离开，都要把它们一份不落地交代掉。
    held: Vec<Held>,
    /// 这项修复里放回执的变量已经有多少个（一项修复最多 64 个）。
    once: usize,
    /// 回执都当场拆开，不包着留到后面：包着的每一处离开都要再拆一遍，变量就多了。
    frugal: bool,
    /// 这个程序不用自己定义的类型：三个里有一个是这样，老的那几种程序包才照旧有人打。
    plain: bool,
    /// 造的是探针、而且这一个用缓冲区（探针里五个有三个是这样）。检查和修复里不能有。
    buffers: bool,
    /// 每个缓冲区最多放几个（名字不重复，出了作用域的也留着）。
    caps: Vec<(String, u32)>,
    /// 造的是探针、而且它的函数里可以有调用自己的（S25）。检查和修复里不能有。
    recursion: bool,
}

/// 一项修复里放回执和结论的变量最多这么多个（`wye_core::rules::MAX_ONCE`）。
const MAX_ONCE: usize = 64;

/// 一份还没有交代的回执放在哪个变量里，包了几层。
#[derive(Clone)]
enum Held {
    /// `Change`：一定有。
    Sure(String),
    /// `Option<Change>`：真的改了才有。
    Maybe(String),
    /// `Result<Option<Change>, FsError>`：动手的结果原样留着。
    Whole(String),
}

/// 缓冲区的成员是什么类型，写出来的样子。
fn item_text(ty: T) -> &'static str {
    match ty {
        T::IntBuf => "Int",
        T::ByteBuf => "Byte",
        T::StrBuf => "Str",
        _ => "Kind",
    }
}

impl Gen {
    /// [`DATA`] 里挑一种（第几个）：不用自己定义的类型的程序只在前七种里挑。
    fn datum(&mut self) -> usize {
        let n = if self.plain { 7 } else { DATA.len() };
        self.rng.below(n)
    }

    fn fresh(&mut self) -> String {
        self.count += 1;
        format!("v{}", self.count)
    }

    fn declare(&mut self, name: &str, ty: T, mutable: bool, wild: bool) {
        self.vars.push(Var { name: name.into(), ty, mutable, used: false, wild });
    }

    fn var(&mut self, ty: T) -> Option<String> {
        let tame = !self.rng.chance(5);
        let found: Vec<usize> = (0..self.vars.len()).filter(|i| self.vars[*i].ty == ty && !(tame && self.vars[*i].wild)).collect();
        if found.is_empty() {
            return None;
        }
        // 偏向刚声明的。
        let back = self.rng.below(found.len()).min(self.rng.below(found.len()));
        let v = &mut self.vars[found[found.len() - 1 - back]];
        v.used = true;
        Some(v.name.clone())
    }

    fn has(&self, ty: T) -> bool {
        self.vars.iter().any(|v| v.ty == ty)
    }

    /// 一个不会变、范围也不离谱的整数变量：拿它能写出“这两个数差多少”。
    fn steady(&mut self) -> Option<String> {
        let found: Vec<usize> = (0..self.vars.len()).filter(|i| self.vars[*i].ty == T::Int && !self.vars[*i].mutable && !self.vars[*i].wild).collect();
        if found.is_empty() {
            return None;
        }
        let v = &mut self.vars[found[self.rng.below(found.len())]];
        v.used = true;
        Some(v.name.clone())
    }

    /// 一个不会变的文字变量：只有它能按下标取字节。
    fn fixed(&mut self) -> Option<String> {
        let found: Vec<usize> = (0..self.vars.len()).filter(|i| self.vars[*i].ty == T::Str && !self.vars[*i].mutable).collect();
        if found.is_empty() {
            return None;
        }
        // 偏向刚声明的。
        let back = self.rng.below(found.len()).min(self.rng.below(found.len()));
        let v = &mut self.vars[found[found.len() - 1 - back]];
        v.used = true;
        Some(v.name.clone())
    }

    /// 手里的一个缓冲区：名字、成员的类型、最多放几个。`of` 给了的话，只要成员是这种的。`read` 是“这一处算不算取”
    /// （问长度、按下标取都算；只往里加、只改不算）——一次都没取过的，出作用域之前要补一句。
    fn buffer(&mut self, of: Option<T>, read: bool) -> Option<(String, T, u32)> {
        let item = |ty: T| match ty {
            T::IntBuf | T::ByteBuf => Some(T::Int),
            T::StrBuf => Some(T::Str),
            T::KindBuf => Some(T::Kind),
            _ => None,
        };
        let found: Vec<usize> = (0..self.vars.len()).filter(|i| item(self.vars[*i].ty).is_some_and(|it| of.is_none_or(|want| want == it))).collect();
        if found.is_empty() {
            return None;
        }
        // 偏向刚声明的。
        let back = self.rng.below(found.len()).min(self.rng.below(found.len()));
        let v = &mut self.vars[found[found.len() - 1 - back]];
        v.used |= read;
        let (name, item) = (v.name.clone(), item(v.ty).unwrap());
        let cap = self.caps.iter().find(|(n, _)| *n == name).unwrap().1;
        Some((name, item, cap))
    }

    /// 从缓冲区里取出来的值放进变量 `x`。取出来的整数什么数都可能：多半跟着一句把它限住的话。
    fn got(&mut self, x: &str, item: T) -> String {
        if item == T::Int {
            return self.tame(x);
        }
        self.declare(x, item, false, false);
        String::new()
    }

    /// 放进缓冲区 `b` 的一个值。
    fn member(&mut self, b: &str, item: T, depth: u32) -> String {
        let e = self.expr(item, depth);
        self.fitting(b, e)
    }

    /// 缓冲区 `b` 的成员是字节的话，把整数 `e` 收进 0 到 255 里。偶尔不收、或者收得松了一点：那样的程序多半该拒。
    fn fitting(&mut self, b: &str, e: String) -> String {
        if !self.vars.iter().any(|v| v.name == b && v.ty == T::ByteBuf) {
            return e;
        }
        match self.rng.below(20) {
            0 => e,
            1 => format!("({e}) & 256"),
            2 | 3 => format!("if ({e}) >= 0 {{ 255 }} else {{ 0 }}"),
            4..=6 => format!("if ({e}) == 5 {{ 1 }} else {{ {} }}", self.byte()),
            _ => format!("({e}) & {}", ["255", "255", "0x7f", "31"][self.rng.below(4)]),
        }
    }

    /// 缓冲区（只在探针里）：声明一个；往里加（先看满没满的、满了就离开的、不看的、留出两个的地方加两个的、两支各加一个的、
    /// 在循环里加的、数着圈数加的）；按下标取（先看够不够长的、不看的、取最后一个的、一个一个走的）；
    /// 改成员（先看下标的、不看的、下标是算出来的、头两个对换的）。
    /// 不看就加、不看就取、走过了头的那几种，除非前面一句挨一句数得清，两边都该拒。
    fn buffered(&mut self, depth: u32) -> String {
        let found = if self.rng.chance(80) { self.buffer(None, false) } else { None };
        // 这一回是不是刚声明的、里面还一个都没有：数着圈数加的那一种只在这时候数得清。
        let mut empty = false;
        let (b, item, cap, mut out) = match found {
            Some((b, item, cap)) => (b, item, cap, String::new()),
            None => {
                let (ty, item, text) = [(T::IntBuf, T::Int, "Int"), (T::StrBuf, T::Str, "Str"), (T::ByteBuf, T::Int, "Byte"), (T::KindBuf, T::Kind, "Kind")][self.rng.below(if self.plain { 3 } else { 4 })];
                let cap: u32 = [1, 2, 2, 3, 4, 4, 8, 8, 64, 300, 4096][self.rng.below(11)];
                let b = self.fresh();
                self.vars.push(Var { name: b.clone(), ty, mutable: false, used: false, wild: false });
                self.caps.push((b.clone(), cap));
                let mut out = format!("let mut {b}: [{text}; max {cap}] = []; ");
                // 刚声明就一句挨一句加几个：加了几个是数得清的，不用先看。偶尔多加一个，那就不行了。
                if self.rng.chance(40) {
                    let n = if self.rng.chance(95) { ([1, 1, 2, 3][self.rng.below(4)] as u32).min(cap) } else { cap.min(3) + 1 };
                    for _ in 0..n {
                        out += &format!("{b}.push({}); ", self.member(&b, item, 1));
                    }
                } else {
                    empty = true;
                }
                (b, item, cap, out)
            }
        };
        let k = self.rng.pick(&["0", "0", "0", "1", "2", "7"]);
        let x = self.fresh();
        let op = self.rng.below(40);
        let text = match op {
            // 没满才加。偶尔判断得松了一点，或者用的是 `!=`（它不收窄）。
            0..=7 => {
                let e = self.member(&b, item, 2);
                let cond = if self.rng.chance(93) { format!("{b}.len() < {cap}") } else { [format!("{b}.len() <= {cap}"), format!("{b}.len() < {cap} + 1"), format!("{b}.len() != {cap}")][self.rng.below(3)].clone() };
                format!("if {cond} {{ {b}.push({e}); }} ")
            }
            // 满了就离开。
            8..=10 => {
                let (bail, e) = (self.leave(), self.member(&b, item, 2));
                format!("if {b}.len() >= {cap} {{ {bail} }} {b}.push({e}); ")
            }
            // 不看就加：前面一句挨一句数得清的才过得去。
            11 => format!("{b}.push({}); ", self.member(&b, item, 1)),
            // 留出两个的地方，加两个；有时只留了一个。
            12 | 13 => {
                let (room, e, f) = (if self.rng.chance(85) { "+ 1 " } else { "" }, self.member(&b, item, 1), self.member(&b, item, 1));
                format!("if {b}.len() {room}< {cap} {{ {b}.push({e}); {b}.push({f}); }} ")
            }
            // 两支各加一个：出了分岔，多了正好一个。
            14 | 15 => {
                let (bail, c, e, f) = (self.leave(), self.expr(T::Bool, 1), self.member(&b, item, 1), self.member(&b, item, 1));
                format!("if {b}.len() >= {cap} {{ {bail} }} if {c} {{ {b}.push({e}); }} else {{ {b}.push({f}); }} ")
            }
            // 在循环里加：每圈先看满没满。加的多半是这一圈的那一段文字。
            16..=19 => {
                let (l, lines) = (self.fresh(), self.expr(T::Lines, 2));
                let e = match item {
                    T::Int => self.fitting(&b, format!("({l}).len()")),
                    T::Str if self.rng.chance(70) => l.clone(),
                    T::Str => format!("({l}).trim()"),
                    _ => format!("Kind::Name({l})"),
                };
                self.after(&l, T::Str, &lines, &format!("if {b}.len() < {cap} {{ {b}.push({e}); }} "), depth)
            }
            // 数着圈数加，不看：刚好放得下的过得去（靠一条不变式），多一圈就不行。只在里面还一个都没有的时候才这么写。
            20 | 21 if empty => {
                let i = self.fresh();
                let n = [cap.min(8), cap.min(8), cap.min(8), cap.min(3), cap.min(8) + 1][self.rng.below(5)];
                let e = match item {
                    T::Int => i.clone(),
                    T::Str => self.expr(T::Str, 1),
                    _ => format!("Kind::Num({i})"),
                };
                self.after(&i, T::Int, &format!("0..{n}"), &format!("{b}.push({e}); "), depth)
            }
            20 | 21 => {
                let e = self.member(&b, item, 2);
                format!("if {b}.len() < {cap} {{ {b}.push({e}); }} ")
            }
            // 取：先看够不够长。
            22..=26 => {
                let bail = self.leave();
                let got = self.got(&x, item);
                format!("if {b}.len() <= {k} {{ {bail} }} let {x} = {b}[{k}]; {got}")
            }
            // 长度先放进变量里：要靠“这个变量就是它那时候的长度”。
            27 | 28 => {
                let (n, bail) = (self.fresh(), self.leave());
                let got = self.got(&x, item);
                format!("let {n} = {b}.len(); if {n} < {k} + 1 {{ {bail} }} let {x} = {b}[{k}]; {got}")
            }
            // 不看就取。
            29 => {
                let got = self.got(&x, item);
                format!("let {x} = {b}[{k}]; {got}")
            }
            // 最后一个：长度减一，可能是 -1，先挡住（有时不挡）。
            30 | 31 => {
                let n = self.fresh();
                let guard = if self.rng.chance(90) { format!("if {n} < 0 {{ {} }} ", self.leave()) } else { String::new() };
                let got = self.got(&x, item);
                format!("let {n} = {b}.len() - 1; {guard}let {x} = {b}[{n}]; {got}")
            }
            // 一个一个走：取，有时顺手改。走过了头、往后多看一个的那几种该拒。
            32..=35 => {
                let i = self.fresh();
                let (from, to) = [("0", ""), ("0", ""), ("0", ""), ("0", ""), ("0", ""), ("1", ""), ("0", " - 1"), ("0", " + 1"), ("-1", "")][self.rng.below(9)];
                let at = match self.rng.below(10) {
                    0 => format!("{i} + 1"),
                    1 | 2 => format!("{b}.len() - 1 - {i}"),
                    3 => format!("{i} - 1"),
                    _ => i.clone(),
                };
                let change = if self.rng.chance(35) { format!("{b}[{i}] = {}; ", self.member(&b, item, 1)) } else { String::new() };
                let mark = self.vars.len();
                self.vars.push(Var { name: i.clone(), ty: T::Int, mutable: false, used: true, wild: false });
                let got = self.got(&x, item);
                self.loops += 1;
                let body = self.block(depth);
                self.loops -= 1;
                let rest = self.close(mark);
                format!("for {i} in {from}..{b}.len(){to} {{ let {x} = {b}[{at}]; {got}{change}{rest}{} ", &body[2..])
            }
            // 改一个：先看下标（有时不看）。
            36 | 37 => {
                let e = self.member(&b, item, 2);
                if self.rng.chance(90) { format!("if {k} < {b}.len() {{ {b}[{k}] = {e}; }} ") } else { format!("{b}[{k}] = {e}; ") }
            }
            // 下标是算出来的：两头都比过才能用。有时只比了一头。
            38 => {
                let (i, e, v) = (self.fresh(), self.expr(T::Int, 1), self.member(&b, item, 1));
                let lower = if self.rng.chance(90) { format!("{i} >= 0 && ") } else { String::new() };
                format!("let {i} = {e}; if {lower}{i} < {b}.len() {{ {b}[{i}] = {v}; }} ")
            }
            // 头两个对换。
            _ => {
                let t = self.fresh();
                format!("if {b}.len() > 1 {{ let {t} = {b}[0]; {b}[0] = {b}[1]; {b}[1] = {t}; }} ")
            }
        };
        // 这一句里问过长度、取过成员的话，这个缓冲区就算取过了。
        if text.contains(&format!("{b}.len()")) || text.contains(&format!("= {b}[")) {
            if let Some(v) = self.vars.iter_mut().find(|v| v.name == b) {
                v.used = true;
            }
        }
        out += &text;
        out
    }

    /// 一个字节：多半写成 `b'x'`，有时直接写数。
    fn byte(&mut self) -> &'static str {
        self.rng.pick(&["b'a'", "b':'", "b' '", "b'='", "b','", "b'\\n'", "b'\\0'", "b'\\''", "b'\\\\'", "b'~'", "0x80", "228", "255", "256", "-1"])
    }

    fn text(&mut self) -> String {
        let t = self.rng.pick(&["", ":", " ", ",", "a", "ab", "::", "\\n", "yes", "PermitRootLogin", "0", "17", "x:y:z", "a a a", "一二", "=", "a,b,,c", "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"]);
        format!("\"{t}\"")
    }

    /// 一个给出 `ty` 的表达式。
    fn expr(&mut self, ty: T, depth: u32) -> String {
        if matches!(ty, T::Strs | T::Nums) {
            return self.var(ty).unwrap_or_default();
        }
        if depth == 0 || self.rng.chance(35) {
            if let Some(v) = self.var(ty) {
                return v;
            }
        }
        let d = depth.saturating_sub(1);
        // 手里有缓冲区：问它现在有几个，或者先看够不够长再取一个（取出来的整数什么数都可能，这里不取）。
        if self.buffers && depth > 0 && matches!(ty, T::Int | T::Str | T::Kind) && self.rng.chance(6) {
            let k = self.rng.pick(&["0", "0", "1", "3"]);
            match ty {
                T::Int => {
                    if let Some((b, _, _)) = self.buffer(None, true) {
                        return format!("{b}.len()");
                    }
                }
                _ => {
                    if let Some((b, _, _)) = self.buffer(Some(ty), true) {
                        return format!("(if {k} < {b}.len() {{ {b}[{k}] }} else {{ {} }})", if ty == T::Str { "\"\"" } else { "Kind::Nil" });
                    }
                }
            }
        }
        // 探针里：问外面的代码要一个。
        if self.outside && depth > 0 && self.rng.chance(5) {
            match ty {
                T::Int => {
                    return match self.rng.below(4) {
                        0 | 1 => format!("x_len({})", self.expr(T::Str, d)),
                        2 => format!("x_min({}, {})", self.expr(T::Int, d), self.expr(T::Int, d)),
                        _ => format!("x_liar({})", self.expr(T::Int, d)),
                    };
                }
                T::Bool => return format!("x_odd({}, {})", self.expr(T::Int, d), self.expr(T::Str, d)),
                T::OptInt => return format!("x_half({})", self.expr(T::Int, d)),
                // 交出文字的：多半是守保证的那一条。
                T::Str if self.rng.chance(75) => return format!("x_head({})", self.expr(T::Str, d)),
                T::Str => return format!("x_tall({})", self.expr(T::Str, d)),
                T::OptStr => return format!("x_word({}, {})", self.expr(T::Str, d), self.expr(T::Int, d)),
                _ => {}
            }
        }
        // 让这个值从泛型函数里过一道。
        if depth > 0 && self.rng.chance(4) {
            if let Some(i) = DATA.iter().position(|(t, _)| *t == ty) {
                return self.carried(ty, i, d);
            }
        }
        // 有交出这种类型的函数：调用它。
        if depth > 0 && !self.helpers.is_empty() && self.rng.chance(15) {
            let found: Vec<usize> = (0..self.helpers.len()).filter(|k| self.helpers[*k].ret == ty).collect();
            if !found.is_empty() {
                let k = found[self.rng.below(found.len())];
                return self.invoke(k, d.min(2));
            }
        }
        // 任何类型都可以套一层 if 或者块。
        if depth > 0 && self.rng.chance(6) {
            return match self.rng.below(3) {
                0 => format!("if {} {{ {} }} else {{ {} }}", self.expr(T::Bool, d), self.expr(ty, d), self.expr(ty, d)),
                1 => format!("{{ {} }}", self.expr(ty, d)),
                _ => format!("match {} {{ {} => {}, _ => {} }}", self.expr(T::Str, d), self.text(), self.expr(ty, d), self.expr(ty, d)),
            };
        }
        match ty {
            T::Int => match self.rng.below(if depth == 0 { 1 } else if self.plain { 14 } else { 16 }) {
                // 自己定义的类型里的数：从 enum 的一种情况里拿，先限住；从 struct 里拆出来。
                14 => {
                    let (k, v) = (self.expr(T::Kind, d), self.fresh());
                    format!("match {k} {{ Kind::Num({v}) if {v} >= 0 && {v} <= 40 => {v}, Kind::Both(_, 3 | -4) => 1, Kind::Nil => 0, _ => 2 }}")
                }
                15 if self.has(T::Tok) => {
                    let (t, v) = (self.expr(T::Tok, 0), self.fresh());
                    format!("match {t} {{ Tok {{ at: {v}, kind: _, text: _ }} if {v} > -50 && {v} < 50 => {v}, Tok {{ kind: Kind::Nil, text: \"a\", at: _ }} => 1, _ => 0 }}")
                }
                // 按字节看文字：有多少字节；先看够不够长再取一个；字节的字面量。
                11 => format!("({}).len()", self.expr(T::Str, d)),
                12 => match self.fixed() {
                    Some(s) => {
                        let k = self.rng.pick(&["0", "1", "3", "40"]);
                        format!("(if {s}.len() > {k} {{ {s}[{k}] }} else {{ {} }})", self.byte())
                    }
                    None => self.byte().to_string(),
                },
                13 => self.byte().to_string(),
                8 if self.has(T::Strs) || self.has(T::Nums) => {
                    let ty = if self.has(T::Strs) && (!self.has(T::Nums) || self.rng.chance(60)) { T::Strs } else { T::Nums };
                    format!("{}.len()", self.expr(ty, 0))
                }
                9 if self.has(T::Nums) => {
                    let (a, k) = (self.expr(T::Nums, 0), self.rng.pick(&["0", "1", "3"]));
                    format!("(if {a}.len() > {k} {{ {a}[{k}] }} else {{ 0 }})")
                }
                1 => format!("({} {} {})", self.expr(T::Int, d), self.rng.pick(&["+", "-", "&", "|"]), self.expr(T::Int, d)),
                2 => format!("({} {} {})", self.expr(T::Int, d), self.rng.pick(&["/", "%", "*"]), self.rng.pick(&["2", "3", "10", "-7"])),
                3 => format!("(-{})", self.expr(T::Int, d)),
                4 if self.has(T::Listener) => format!("{}.port", self.expr(T::Listener, 0)),
                5 if self.has(T::Proc) => format!("{}.pid", self.expr(T::Proc, 0)),
                6 => {
                    let v = self.fresh();
                    format!("match {} {{ Some({v}) if {v} >= 0 && {v} <= 40 => {v}, Some(3 | -4) => 1, _ => 2 }}", self.expr(T::OptInt, d))
                }
                7 if self.probe.is_none() => {
                    let (f, v) = (self.file(true), self.fresh());
                    format!("match fs::mode(\"{f}\") {{ Ok({v}) => {v} & 0o777, Err(FsError::NotFound) => 0, Err(_) => 1 }}")
                }
                _ => self.rng.pick(&["0", "1", "2", "7", "13", "100", "0o644"]).to_string(),
            },
            T::Bool => match self.rng.below(if depth == 0 { 1 } else if self.plain { 16 } else { 18 }) {
                16 if self.has(T::Nest) => format!("{}.on", self.expr(T::Nest, 0)),
                16 | 17 => format!("match {} {{ Kind::Nil | Kind::Num(0 | 1) => true, Kind::Name(\"a\") => false, Kind::Both(_, _) => {}, _ => false }}", self.expr(T::Kind, d), self.expr(T::Bool, d.min(1))),
                // 同下面数组的那一种，取的是文字里的字节。
                14 | 15 => match self.fixed() {
                    Some(s) => {
                        let k = self.rng.pick(&["0", "1", "2", "5"]);
                        let other = if self.rng.chance(70) { self.byte().to_string() } else { self.expr(T::Int, d.min(1)) };
                        let (and, or) = if self.rng.chance(10) { ("||", "&&") } else { ("&&", "||") };
                        match self.rng.below(4) {
                            0 => format!("({s}.len() > {k} {and} {s}[{k}] == {other})"),
                            1 => format!("({k} >= {s}.len() {or} {s}[{k}] != {other})"),
                            2 => format!("(!({s}.len() <= {k}) {and} ({s}[{k}] >= {other} {and} {s}[0] < {other}))"),
                            _ => format!("({s}.len() > 0 {and} {s}[{s}.len() - 1] == {other})"),
                        }
                    }
                    None => "false".into(),
                },
                // `&&`、`||` 右边靠左边才算得过去的：下标、除数。十回里有一回方向是反的，该被拒。
                10 | 11 if self.has(T::Strs) || self.has(T::Nums) => {
                    let ty = if self.has(T::Strs) && (!self.has(T::Nums) || self.rng.chance(60)) { T::Strs } else { T::Nums };
                    let (a, k) = (self.expr(ty, 0), self.rng.pick(&["0", "1", "2", "5"]));
                    let other = self.expr(if ty == T::Strs { T::Str } else { T::Int }, d.min(1));
                    let (and, or) = if self.rng.chance(10) { ("||", "&&") } else { ("&&", "||") };
                    match self.rng.below(3) {
                        0 => format!("({a}.len() > {k} {and} {a}[{k}] == {other})"),
                        1 => format!("({k} >= {a}.len() {or} {a}[{k}] != {other})"),
                        _ => format!("(!({a}.len() <= {k}) {and} ({a}[{k}] == {other} {and} {a}[0] == {other}))"),
                    }
                }
                12 | 13 => match self.steady() {
                    Some(n) => {
                        let (and, or) = if self.rng.chance(10) { ("||", "&&") } else { ("&&", "||") };
                        match self.rng.below(3) {
                            0 => format!("({n} > 0 {and} (100 / {n}) > 1)"),
                            1 => format!("({n} >= 0 {or} (7 % {n}) == 0)"),
                            _ => format!("(({n} < -2 {or} {n} > 5) {and} (1000 / {n}) != 3)"),
                        }
                    }
                    None => "true".into(),
                },
                1 => format!("({} {} {})", self.expr(T::Int, d), self.rng.pick(&["<", "<=", ">", ">=", "==", "!="]), self.expr(T::Int, d)),
                2 => format!("({} {} {})", self.expr(T::Bool, d), self.rng.pick(&["&&", "||", "==", "!="]), self.expr(T::Bool, d)),
                3 => format!("(!{})", self.expr(T::Bool, d)),
                4 | 5 => format!("({}).{}({})", self.expr(T::Str, d), self.rng.pick(&["starts_with", "ends_with", "contains", "eq_ignore_case"]), self.expr(T::Str, d)),
                6 => format!("({}).is_empty()", self.expr(T::Str, d)),
                7 => format!("({} {} {})", self.expr(T::Str, d), self.rng.pick(&["==", "!="]), self.expr(T::Str, d)),
                8 if self.probe.is_none() => format!("fs::exists(\"{}\")", self.file(true)),
                9 if self.has(T::Listener) => format!("{}.loopback()", self.expr(T::Listener, 0)),
                _ => self.rng.pick(&["true", "false"]).to_string(),
            },
            T::Str => match self.rng.below(if depth == 0 { 1 } else if self.plain { 7 } else { 8 }) {
                7 if self.has(T::Tok) && self.rng.chance(50) => format!("{}.text", self.expr(T::Tok, 0)),
                7 if self.has(T::Nest) && self.rng.chance(50) => format!("{}.tok.text", self.expr(T::Nest, 0)),
                7 => {
                    let (k, v, w, other) = (self.expr(T::Kind, d), self.fresh(), self.fresh(), self.text());
                    format!("match {k} {{ Kind::Name({v}) => {v}, Kind::Both({w}, _) => {w}, _ => {other} }}")
                }
                5 if self.has(T::Strs) => {
                    let (a, k) = (self.expr(T::Strs, 0), self.rng.pick(&["0", "1", "6"]));
                    format!("(if {k} < {a}.len() {{ {a}[{k}] }} else {{ \"\" }})")
                }
                1 | 2 => format!("({}).trim()", self.expr(T::Str, d)),
                3 if self.has(T::Listener) => format!("{}.process", self.expr(T::Listener, 0)),
                4 if self.has(T::Proc) => format!("{}.name", self.expr(T::Proc, 0)),
                _ => self.text(),
            },
            T::OptInt => format!("({}).parse_int()", self.expr(T::Str, d)),
            T::OptStr => match self.rng.below(3) {
                // 从第几个字节起的几个字节：多半是小的数，有时是算出来的。
                2 => {
                    let t = self.expr(T::Str, d);
                    let (from, len) = if self.rng.chance(70) { (self.rng.pick(&["0", "1", "2", "5", "-1"]).to_string(), self.rng.pick(&["0", "1", "3", "4", "100", "-2"]).to_string()) } else { (self.expr(T::Int, d.min(1)), self.expr(T::Int, d.min(1))) };
                    format!("({t}).substr({from}, {len})")
                }
                0 => format!("({}).nth({})", self.expr(T::Lines, d), self.expr(T::Int, d.min(1))),
                _ => format!("({}).strip_prefix({})", self.expr(T::Str, d), self.expr(T::Str, d.min(1))),
            },
            T::OptPair => format!("({}).split_once({})", self.expr(T::Str, d), self.expr(T::Str, d.min(1))),
            T::Pair => format!("({}, {})", self.expr(T::Str, d), self.expr(T::Int, d)),
            T::Lines => match self.rng.below(2) {
                0 => format!("({}).lines()", self.expr(T::Str, d)),
                _ => format!("({}).split({})", self.expr(T::Str, d), self.expr(T::Str, d.min(1))),
            },
            T::Ports => {
                self.ports = true;
                "host::listeners()".into()
            }
            T::Procs => {
                self.procs = true;
                "host::procs()".into()
            }
            T::Kind => match self.rng.below(if depth == 0 { 1 } else { 8 }) {
                1 => format!("Kind::Num({})", self.expr(T::Int, d)),
                2 => format!("Kind::Name({})", self.expr(T::Str, d)),
                3 => format!("Kind::Both({}, {})", self.expr(T::Str, d), self.expr(T::Int, d)),
                4 if self.has(T::Tok) => format!("{}.kind", self.expr(T::Tok, 0)),
                5 if self.has(T::Nest) => format!("{}.tok.kind", self.expr(T::Nest, 0)),
                6 if self.has(T::Nest) => {
                    let (n, v, other) = (self.expr(T::Nest, 0), self.fresh(), self.expr(T::Kind, d));
                    format!("match {n}.alt {{ Some({v}) => {v}, None => {other} }}")
                }
                _ => "Kind::Nil".into(),
            },
            // 成员照定义里的先后写。
            T::Tok => match self.rng.below(if depth == 0 { 1 } else { 5 }) {
                1 if self.has(T::Nest) => format!("{}.tok", self.expr(T::Nest, 0)),
                _ => format!("Tok {{ kind: {}, text: {}, at: {} }}", self.expr(T::Kind, d), self.expr(T::Str, d), self.expr(T::Int, d)),
            },
            T::Nest => {
                let tok = self.expr(T::Tok, d);
                let alt = match self.rng.below(3) {
                    0 => "None".to_string(),
                    1 => format!("Some({})", self.expr(T::Kind, d)),
                    _ => format!("if {} {{ Some({}) }} else {{ None }}", self.expr(T::Bool, d.min(1)), self.expr(T::Kind, d)),
                };
                format!("Nest {{ tok: {tok}, alt: {alt}, on: {} }}", self.expr(T::Bool, d))
            }
            // 只能从表里来；没有的话由调用方避开。
            T::Listener | T::Proc | T::Files | T::File | T::Content | T::Strs | T::Nums => self.var(ty).unwrap_or_default(),
            // 缓冲区不是值：没有哪里会来要。
            T::IntBuf | T::ByteBuf | T::StrBuf | T::KindBuf => unreachable!("缓冲区不能当值用"),
        }
    }

    /// 一个给出 `ty`（[`DATA`] 里的第 `i` 个）的表达式：值是从泛型函数里过了一道的。记号见 [`CARRIERS`]。
    fn carried(&mut self, ty: T, i: usize, d: u32) -> String {
        match self.rng.below(12) {
            // 写着 `Eq` 的：比两个同一种的值，Int、Bool、Str 里挑一种（[`DATA`] 的前三个）。
            9 | 10 if ty == T::Bool => {
                let j = self.rng.below(3);
                let name = if self.rng.chance(60) { "g_same" } else { "g_differ" };
                format!("{name}@{j}@({}, {})", self.expr(DATA[j].0, d), self.expr(DATA[j].0, d))
            }
            0 | 1 => format!("g_pick@{i}@({}, {}, {})", self.expr(T::Bool, d.min(1)), self.expr(ty, d), self.expr(ty, d)),
            2 => format!("g_both@{i}@({}, {}, {})", self.expr(T::Bool, d.min(1)), self.expr(ty, d), self.expr(ty, d)),
            3 | 4 if ty == T::Int => format!("g_or@{i}@({}, {})", self.expr(T::OptInt, d), self.expr(ty, d)),
            3 | 4 if ty == T::Str => format!("g_or@{i}@({}, {})", self.expr(T::OptStr, d), self.expr(ty, d)),
            3 | 4 if ty == T::OptInt => format!("g_some@0@({})", self.expr(T::Int, d)),
            3 | 4 if ty == T::OptStr => format!("g_some@2@({})", self.expr(T::Str, d)),
            5 | 6 => {
                let j = self.datum();
                format!("g_left@{i}_{j}@({}, {})", self.expr(ty, d), self.expr(DATA[j].0, d.min(1)))
            }
            7 => format!("g_cap@{i}@({})", self.expr(ty, d)),
            8 => format!("g_nth@{i}@({}, {}, {})", self.expr(ty, d), self.expr(ty, d), self.rng.pick(&["0", "1", "1", "2"])),
            _ => format!("g_keep@{i}@({})", self.expr(ty, d)),
        }
    }

    /// 调用第 `k` 个函数。
    fn invoke(&mut self, k: usize, depth: u32) -> String {
        self.helpers[k].called = true;
        let (name, params, caps) = (self.helpers[k].name.clone(), self.helpers[k].params.clone(), self.helpers[k].caps.clone());
        // 借出去的缓冲区。手里没有合适的，就在这次调用外面套一对花括号，当场声明一个。
        let (mut fresh, mut taken) = (String::new(), Vec::new());
        // 契约里写了两个参数的关系：多半给两个看得出关系的（同一个变量和它加上一点），少数随便给。
        let mut tied: Vec<(usize, String)> = Vec::new();
        if let Some((a, b)) = self.helpers[k].tied {
            if self.rng.chance(75) {
                let more = self.rng.pick(&["0", "1", "3", "5", "50"]);
                let steady = if self.rng.chance(80) { self.steady() } else { None };
                tied = match steady {
                    Some(v) => vec![(b, format!("({v} + {more})")), (a, v)],
                    None => {
                        let (x, y) = [("1", "7"), ("0", "0"), ("2", "3"), ("7", "1")][self.rng.below(4)];
                        vec![(a, x.into()), (b, y.into())]
                    }
                };
            }
        }
        // 调用自己的函数：深度多半给一个写明的范围里的数。
        let deep = self.helpers[k].depth;
        let mut args = Vec::new();
        for (i, ty) in params.iter().enumerate() {
            if caps[i] > 0 {
                let v = self.lendable(*ty, caps[i], &taken).unwrap_or_else(|| {
                    let v = self.fresh();
                    fresh += &format!("let mut {v}: [{}; max {}] = []; ", item_text(*ty), caps[i]);
                    v
                });
                args.push(format!("&mut {v}"));
                taken.push(v);
                continue;
            }
            args.push(match (tied.iter().find(|t| t.0 == i), deep) {
                (Some((_, given)), _) => given.clone(),
                (None, Some((at, lo, hi))) if at == i && self.rng.chance(92) => (lo + self.rng.below((hi - lo + 1) as usize) as i64).to_string(),
                (None, _) => self.expr(*ty, depth),
            });
        }
        let call = format!("{name}({})", args.join(", "));
        if fresh.is_empty() { call } else { format!("{{ {fresh}{call} }}") }
    }

    /// 手里一个能借给这种参数的缓冲区：成员的类型、最多几个都要一样，而且这一次调用里还没有借过。借出去就算用过了。
    fn lendable(&mut self, ty: T, cap: u32, taken: &[String]) -> Option<String> {
        let found: Vec<usize> = (0..self.vars.len()).filter(|i| self.vars[*i].ty == ty && !taken.contains(&self.vars[*i].name) && self.caps.iter().any(|(n, c)| *n == self.vars[*i].name && *c == cap)).collect();
        if found.is_empty() {
            return None;
        }
        let v = &mut self.vars[found[self.rng.below(found.len())]];
        v.used = true;
        Some(v.name.clone())
    }

    /// 次数用完以后交出的那个值：写死的，类型是函数交出来的那一种。
    fn spare(&mut self, ty: T) -> &'static str {
        let of: &[&'static str] = match ty {
            T::Int => &["0", "-1", "7", "0"],
            T::Bool => &["false", "true"],
            T::Str => &["\"\"", "\"完\""],
            T::OptInt => &["None", "Some(3)", "Some(-2)"],
            T::OptStr => &["None", "Some(\"x\")"],
            T::OptPair => &["None", "Some((\"a\", \"\"))"],
            T::Pair => &["(\"k\", 1)", "(\"\", -1)"],
            T::Kind => &["Kind::Nil", "Kind::Both(\"b\", 2)", "Kind::Num(-4)"],
            T::Tok => &["Tok { kind: Kind::Nil, text: \"t\", at: 0 }"],
            _ => &["Nest { tok: Tok { kind: Kind::Name(\"n\"), text: \"\", at: 1 }, alt: Some(Kind::Nil), on: true }"],
        };
        self.rng.pick(of)
    }

    /// 函数 `name` 调用它自己的一句：结果放进一个新的变量。参数多半原样往下传（一定合契约），深度多半减一。
    /// 调用自己交回来的数，核对的时候只知道是个整数（或者在保证的范围里）：当成什么数都可能的来用。
    fn again(&mut self, name: &str, params: &[(String, T, String, bool)], ret: T) -> String {
        let (mut args, mut taken) = (Vec::new(), Vec::new());
        for (i, (v, ty, _, _)) in params.iter().enumerate() {
            // 借来的缓冲区：多半接着往下借，有时换成函数自己的一个（每一层各有各的）。
            if let Some(cap) = self.caps.iter().find(|(n, _)| n == v).map(|(_, cap)| *cap) {
                let own = if self.rng.chance(35) || taken.contains(v) { self.lendable(*ty, cap, &taken) } else { None };
                let Some(b) = own.or_else(|| (!taken.contains(v)).then(|| v.clone())) else { return String::new() };
                args.push(format!("&mut {b}"));
                taken.push(b);
                continue;
            }
            args.push(if i + 1 == params.len() {
                // 减得多了会比下限还小：那样的程序两边都该拒，少造。
                if self.rng.chance(3) { format!("{v} - 2") } else { format!("{v} - 1") }
            } else if self.rng.chance(88) {
                v.clone()
            } else {
                self.expr(*ty, 1)
            });
        }
        let v = self.fresh();
        self.declare(&v, ret, false, ret == T::Int);
        format!("let {v} = {name}({}); ", args.join(", "))
    }

    /// 造几个函数，给出它们各自的源文本。纯计算：不碰系统、不下结论；后造的可以调用先造的。
    fn helpers(&mut self) -> Vec<String> {
        let mut out = Vec::new();
        if self.rng.chance(50) {
            return out;
        }
        for k in 0..1 + self.rng.below(3) {
            let (ret, ret_text) = DATA[self.datum()];
            // 带不带契约。带的话：有文字的参数写明最长多少，整数参数多半给个范围，交出整数的有时给个保证。
            // 范围和长度大多给得宽（调用的地方给什么都行），少数给得窄——那样的程序两边都该拒。
            // 会不会调用自己（只在探针里）：会的话一定带契约，最后多一个整数参数当深度。
            let recursive = self.recursion && self.rng.chance(45);
            // 收不收缓冲区（只在探针里）：收的话也一定带契约。
            let lent = if self.buffers && self.rng.chance(45) { 1 + self.rng.below(2) } else { 0 };
            let contracted = recursive || lent > 0 || self.rng.chance(45);
            // 每个参数：名字，类型，类型的写法（带着 max），是不是什么数都可能。
            let mut params: Vec<(String, T, String, bool)> = Vec::new();
            let mut requires: Vec<String> = Vec::new();
            // 有的带契约的函数头两个参数一定是整数：它们之间才写得出关系。
            let pair = contracted && self.rng.chance(40);
            for i in 0..if pair { 2 + self.rng.below(2) } else { self.rng.below(4) } {
                let (v, (ty, text)) = (self.fresh(), DATA[if pair && i < 2 { 0 } else { self.datum() }]);
                let (mut text, mut wild) = (text.to_string(), false);
                if contracted && matches!(ty, T::Str | T::OptStr | T::OptPair | T::Pair | T::Kind | T::Tok | T::Nest) {
                    text = format!("{text} max {}", self.rng.pick(&["1M", "1M", "1M", "4K", "4K", "4K", "2000", "2000", "200", "65", "1"]));
                }
                if contracted && ty == T::Int {
                    if self.rng.chance(70) {
                        let form = self.rng.pick(&["V >= -1000000000 && V <= 1000000000", "-1000000000 <= V && 1000000000 >= V", "V > -70000 && V < 70000", "V >= 0 && V <= 64", "V <= 100000", "V >= -3", "V == 7"]);
                        requires.push(form.replace('V', &v));
                    } else {
                        // 没有要求的整数什么都可能：直接拿来算会被拒，所以少用。
                        wild = true;
                    }
                }
                params.push((v, ty, text, wild));
            }
            // 收的缓冲区插在随便哪个位置上（头两个参数要写关系的话，插在它们后面，免得挪了位置）。最多几个多半很小：容易满。
            for _ in 0..lent {
                let (v, ty, cap) = (self.fresh(), [T::IntBuf, T::StrBuf, T::ByteBuf, T::KindBuf][self.rng.below(if self.plain { 3 } else { 4 })], [1u32, 2, 2, 3, 4, 4, 8, 8, 64][self.rng.below(9)]);
                let at = if pair { params.len() } else { self.rng.below(params.len() + 1) };
                params.insert(at, (v.clone(), ty, format!("&mut [{}; max {cap}]", item_text(ty)), false));
                self.caps.push((v, cap));
            }
            // 两个整数参数之间的关系，结果和参数之间的关系：只看各自的范围是核对不了的。深度不算在里面：它每一层都在变。
            let ints: Vec<usize> = (0..params.len()).filter(|i| params[*i].1 == T::Int).collect();
            let mut deep = None;
            if recursive {
                let (v, lo) = (self.fresh(), [0, 0, 0, 1][self.rng.below(4)]);
                let hi = lo + [1, 2, 5, 9][self.rng.below(4)];
                requires.push(format!("{v} >= {lo} && {v} <= {hi}"));
                deep = Some((params.len(), lo, hi));
                params.push((v, T::Int, "Int".into(), false));
            }
            let tied = (contracted && ints.len() >= 2 && self.rng.chance(60)).then(|| (ints[0], ints[1]));
            if let Some((a, b)) = tied {
                let form = self.rng.pick(&["A <= B", "A <= B", "A < B", "A + 3 <= B", "A <= B && B - A <= 50", "A == B", "2 * A <= B + B", "A - B < 1"]);
                requires.push(form.replace('A', &params[a].0).replace('B', &params[b].0));
            }
            let mut contract = if requires.is_empty() { String::new() } else { format!(" requires {}", requires.join(" && ")) };
            let mut answers = Vec::new();
            // 调用自己的函数不写“结果和参数的关系”：次数用完以后交出的那个写死的值守不住它。
            if contracted && !recursive && ret == T::Int && !ints.is_empty() && self.rng.chance(45) {
                let (a, b) = (params[ints[0]].0.clone(), params[*ints.last().unwrap()].0.clone());
                let form = self.rng.pick(&["result >= A", "result == A", "result >= A && result <= A + 10", "result - A <= 5 && A <= result", "result >= A && result <= B", "A <= result && result <= 1000000000000", "result <= B"]);
                contract += &format!(" ensures {}", form.replace('A', &a).replace('B', &b));
                answers = vec![a.clone(), a.clone(), b.clone(), format!("({a} + 1)"), format!("if {a} < {b} {{ {a} }} else {{ {b} }}"), format!("({a} + ({b} - {a}))")];
            } else if contracted && ret == T::Int && self.rng.chance(50) {
                contract += self.rng.pick(&[" ensures result >= -1000000000000 && result <= 1000000000000", " ensures result >= -1000000000000 && result <= 1000000000000", " ensures result >= -1000000000000 && result <= 1000000000000", " ensures -70000 < result && result < 70000", " ensures result >= 0 && result <= 100", " ensures result <= 5000"]);
            }
            // 函数体里只看得到参数；和探针一样，最后交出一个值，`return` 也交这种值。
            self.probe = Some(ret);
            self.answers = answers;
            params.iter().for_each(|(v, ty, _, wild)| self.declare(v, *ty, false, *wild));
            let mut body = String::new();
            if let Some((at, lo, _)) = deep {
                contract += &format!(" decreases {} calls {} else {}", params[at].0, [1, 2, 5, 40][self.rng.below(4)], self.spare(ret));
                // 深度到了下限就不再往下走。偶尔不写这一句：那样的程序两边都该拒（深度可能减到下限以下）。
                if !self.rng.chance(4) {
                    body += &format!("if {} <= {lo} {{ return {}; }} ", params[at].0, self.finding());
                }
            }
            let mut calls = 0;
            for _ in 0..self.rng.below(4) {
                // 收缓冲区的函数：多半是冲着它去的。
                body += &if lent > 0 && self.rng.chance(60) { self.buffered(1) } else { self.stmt(2) };
                if deep.is_some() && self.rng.chance(45) {
                    calls += 1;
                    // 有时在循环里调用：走到一半的循环，里面那一层回来以后要接着走。
                    if self.rng.chance(30) {
                        let mark = self.vars.len();
                        let call = self.again(&format!("f{k}"), &params, ret);
                        body += &format!("for _ in 0..{} {{ {call}{}}} ", 1 + self.rng.below(3), self.close(mark));
                    } else {
                        body += &self.again(&format!("f{k}"), &params, ret);
                    }
                }
            }
            if deep.is_some() && calls == 0 {
                body += &self.again(&format!("f{k}"), &params, ret);
            }
            let last = self.finding();
            body += &self.close(0);
            self.probe = None;
            self.answers.clear();
            let list: Vec<String> = params.iter().map(|(v, _, text, _)| format!("{v}: {text}")).collect();
            out.push(format!("fn f{k}({}) -> {ret_text}{contract} {{ {body}{last} }} ", list.join(", ")));
            self.helpers.push(Helper { name: format!("f{k}"), params: params.iter().map(|p| p.1).collect(), caps: params.iter().map(|p| self.caps.iter().find(|(n, _)| *n == p.0).map_or(0, |(_, cap)| *cap)).collect(), ret, called: false, tied, depth: deep });
        }
        out
    }

    /// 还没有被调用过的函数，各调用一次（写了不用是不许的）。
    fn call_the_rest(&mut self) -> String {
        let mut out = String::new();
        for k in (0..self.helpers.len()).rev() {
            if !self.helpers[k].called {
                let (call, v, ty) = (self.invoke(k, 2), self.fresh(), self.helpers[k].ret);
                self.declare(&v, ty, false, false);
                out += &format!("let {v} = {call}; ");
            }
        }
        out
    }

    /// 函数写在前面还是后面都行。
    fn place(&mut self, helpers: String, main: String) -> String {
        if self.rng.chance(50) { format!("{helpers}{main}") } else { format!("{main} {helpers}") }
    }

    /// 同上，带着调用泛型函数的记号：泛型函数的定义放前面还是后面也在这里定。
    fn mark(&mut self, helpers: String, main: String) -> Marked {
        let text = self.place(helpers, main);
        Marked { text, front: self.rng.chance(50), own: (self.rng.chance(50), self.rng.chance(50)) }
    }

    /// 从自己定义的类型里拆出来的整数放进变量 `v`：多半跟着一句把它限住的话，不然它什么数都可能。
    fn tame(&mut self, v: &str) -> String {
        let guarded = self.rng.chance(85);
        self.declare(v, T::Int, false, !guarded);
        if !guarded {
            return String::new();
        }
        let (lo, hi) = (self.rng.pick(&["0", "1", "-3"]), self.rng.pick(&["9", "20", "64"]));
        format!("if {v} < {lo} || {hi} < {v} {{ {} }} ", self.leave())
    }

    /// `match` 的一支：模式里的变量先声明好，后面是一对花括号里随便造的几句。`first` 放在最前面。
    fn arm(&mut self, vars: &[(&str, T)], depth: u32) -> String {
        let mark = self.vars.len();
        let mut first = String::new();
        for (v, ty) in vars {
            if *ty == T::Int {
                first += &self.tame(v);
            } else {
                self.declare(v, *ty, false, false);
            }
        }
        let body = self.block(depth);
        let rest = self.close(mark);
        format!("{{ {first}{rest}{}", &body[2..])
    }

    fn file(&mut self, stat: bool) -> &'static str {
        let i = self.rng.below(FILES.len());
        *(if stat { &mut self.stats[i] } else { &mut self.reads[i] }) = true;
        FILES[i]
    }

    fn leave(&mut self) -> String {
        match self.rng.below(if self.loops > 0 { 6 } else { 2 }) {
            2 | 3 => "continue;".into(),
            4 => "break;".into(),
            _ => format!("return {};", self.finding()),
        }
    }

    /// 最后要交出来的东西。
    fn finding(&mut self) -> String {
        if !self.answers.is_empty() && self.rng.chance(85) {
            return self.answers[self.rng.below(self.answers.len())].clone();
        }
        if let Some(ty) = self.probe {
            return self.expr(ty, 2);
        }
        if self.fix {
            let held = self.held.clone();
            return self.settle(&held, None);
        }
        self.rng.pick(&["Finding::pass()", "Finding::hit(\"甲\")", "Finding::hit(\"乙\")", "Finding::skipped(\"丙\")"]).into()
    }

    /// 修复的结论：手里的回执一份不落地交代掉。`got` 是已经拆出来、并到一起的那一份。
    /// 真的有回执，就留下或者改回去；一份都没有，才说得了“不用改”“没改成”。
    fn settle(&mut self, held: &[Held], got: Option<String>) -> String {
        let Some((first, rest)) = held.split_first() else {
            return match got {
                Some(c) => format!("Outcome::{}", self.rng.pick(&["done(#, \"甲\")", "done(#, \"丁\")", "reverted(#, \"戊\")"]).replace('#', &c)),
                None => self.rng.pick(&["Outcome::nothing(\"乙\")", "Outcome::failed(\"丙\")"]).into(),
            };
        };
        // 两份并成一份，谁在前面都行。
        let flip = self.rng.chance(50);
        let join = |got: &Option<String>, v: &str| match got {
            Some(c) if flip => format!("{v}.with({c})"),
            Some(c) => format!("{c}.with({v})"),
            None => v.to_string(),
        };
        match first {
            Held::Sure(name) => self.settle(rest, Some(join(&got, name))),
            Held::Maybe(name) => {
                let v = self.fresh();
                self.once += 1;
                let (yes, no) = (self.settle(rest, Some(join(&got, &v))), self.settle(rest, got));
                if self.rng.chance(50) {
                    format!("match {name} {{ Some({v}) => {yes}, None => {no} }}")
                } else {
                    format!("match {name} {{ None => {no}, Some({v}) => {yes} }}")
                }
            }
            Held::Whole(name) => {
                let v = self.fresh();
                self.once += 1;
                let (yes, no, failed) = (self.settle(rest, Some(join(&got, &v))), self.settle(rest, got.clone()), self.settle(rest, got));
                format!("match {name} {{ Ok(Some({v})) => {yes}, Ok(None) => {no}, Err(_) => {failed} }}")
            }
        }
    }

    /// 对第 i 个文件动一次手。只在程序体的最外面一层叫它：每个文件一处，不在循环里。
    fn act(&mut self, i: usize) -> String {
        let demote = self.rng.chance(40);
        self.acts[i] = Some(demote);
        let call = format!("fs::{}(\"{}\")", if demote { "demote" } else { "tighten" }, FILES[i]);
        let v = self.fresh();
        self.once += 1;
        // 真的改了，当场带着这一份（和手里原有的）离开。
        let leave = |g: &mut Gen| {
            g.held.push(Held::Sure(v.clone()));
            let out = g.finding();
            g.held.pop();
            out
        };
        let shape = if self.frugal { 2 + self.rng.below(5) } else { self.rng.below(8) };
        match shape {
            // 改不了就离开；改了没有，留在一个变量里，后面每一处离开都要拆开来交代。
            0 | 1 => {
                let bail = self.finding();
                self.held.push(Held::Maybe(v.clone()));
                format!("let Ok({v}) = {call} else {{ return {bail}; }}; ")
            }
            // 真的改了才往下走：没改、改不了都离开。
            2 => {
                let bail = self.finding();
                self.held.push(Held::Sure(v.clone()));
                format!("let Ok(Some({v})) = {call} else {{ return {bail}; }}; ")
            }
            // 结果原样留着。
            3 if !self.frugal => {
                self.held.push(Held::Whole(v.clone()));
                format!("let {v} = {call}; ")
            }
            // 三种结果各走各的：真的改了当场离开；改不了有时接着往下走。
            3..=5 => {
                let gone = leave(self);
                let bail = if self.rng.chance(70) { format!("return {};", self.finding()) } else { String::new() };
                format!("match {call} {{ Ok(Some({v})) => {{ return {gone}; }}, Ok(None) => {{}}, Err(_) => {{ {bail} }} }} ")
            }
            // 有条件才动手：这一次执行里可能根本没做。
            6 => {
                let (c, gone, bail) = (self.expr(T::Bool, 2), leave(self), self.finding());
                format!("if {c} {{ match {call} {{ Ok(Some({v})) => {{ return {gone}; }}, Ok(None) => {{}}, Err(_) => {{ return {bail}; }} }} }} ")
            }
            // 改不了当成没改。中间那个 `changed` 也是一个放回执的变量。
            _ => {
                self.once += 1;
                self.held.push(Held::Maybe(v.clone()));
                format!("let {v}: Option<Change> = match {call} {{ Ok(changed) => changed, Err(_) => None }}; ")
            }
        }
    }

    /// 一对花括号里的几句话。里面声明的变量，出去之前保证都用过。
    fn block(&mut self, depth: u32) -> String {
        let mark = self.vars.len();
        let mut out = String::from("{ ");
        for _ in 0..self.rng.below(4) {
            out += &self.stmt(depth);
        }
        out += &self.close(mark);
        if self.rng.chance(15) {
            out += &self.leave();
        }
        out + " }"
    }

    fn close(&mut self, mark: usize) -> String {
        let mut out = String::new();
        for v in self.vars.split_off(mark).into_iter().filter(|v| !v.used) {
            let n = &v.name;
            out += &match v.ty {
                T::Int => format!("if {n} == 5 {{ }} "),
                T::Bool => format!("if {n} {{ }} "),
                T::Str => format!("if {n}.is_empty() {{ }} "),
                T::OptInt | T::OptStr | T::OptPair => format!("match {n} {{ Some(_) => {{}}, None => {{}} }} "),
                T::Pair => format!("let (_, _) = {n}; "),
                T::File => format!("let (_, _) = {n}; "),
                T::Content => format!("match {n} {{ Ok(_) => {{}}, Err(_) => {{}} }} "),
                T::Lines | T::Ports | T::Procs | T::Files | T::Strs | T::Nums => format!("for _ in {n} {{ }} "),
                T::Listener => format!("if {n}.loopback() {{ }} "),
                T::Proc => format!("if {n}.pid > 1 {{ }} "),
                T::Kind => format!("match {n} {{ Kind::Nil => {{}}, _ => {{}} }} "),
                T::Tok => format!("if {n}.text.is_empty() {{ }} "),
                T::Nest => format!("if {n}.on {{ }} "),
                // 一次都没取过的缓冲区：问一下它的长度。
                T::IntBuf | T::ByteBuf | T::StrBuf | T::KindBuf => format!("if {n}.len() > 0 {{ }} "),
            };
        }
        out
    }

    fn stmt(&mut self, depth: u32) -> String {
        const TYPES: [T; 13] = [T::Int, T::Int, T::Bool, T::Str, T::Str, T::Lines, T::OptStr, T::Pair, T::OptPair, T::OptInt, T::Kind, T::Tok, T::Nest];
        let d = depth.saturating_sub(1);
        // 用缓冲区的探针里，八句里有一句是冲着缓冲区去的。
        if self.buffers && depth > 0 && self.rng.chance(12) {
            return self.buffered(d);
        }
        match self.rng.below(if depth == 0 { 4 } else if self.plain { 29 } else { 32 }) {
            // 把 struct 拆开。模式里成员的先后随便。
            29 => {
                let (e, a, b, c) = (self.expr(T::Tok, 2), self.fresh(), self.fresh(), self.fresh());
                self.declare(&a, T::Kind, false, false);
                self.declare(&b, T::Str, false, false);
                let guard = self.tame(&c);
                let mut parts = [format!("kind: {a}"), format!("text: {b}"), format!("at: {c}")];
                parts.rotate_left(self.rng.below(3));
                format!("let Tok {{ {} }} = {e}; {guard}", parts.join(", "))
            }
            // enum 是这一种情况才往下走。
            30 => {
                let (e, bail, a) = (self.expr(T::Kind, 2), self.leave(), self.fresh());
                match self.rng.below(3) {
                    0 => {
                        let b = self.fresh();
                        self.declare(&a, T::Str, false, false);
                        let guard = self.tame(&b);
                        format!("let Kind::Both({a}, {b}) = {e} else {{ {bail} }}; {guard}")
                    }
                    1 => {
                        self.declare(&a, T::Str, false, false);
                        format!("let Kind::Name({a}) = {e} else {{ {bail} }}; ")
                    }
                    _ => {
                        let guard = self.tame(&a);
                        format!("let Kind::Num({a}) = {e} else {{ {bail} }}; {guard}")
                    }
                }
            }
            // 每种情况各走各的。
            31 => {
                let (e, n, s, t, m) = (self.expr(T::Kind, 2), self.fresh(), self.fresh(), self.fresh(), self.fresh());
                // 有时后两种并成一支“别的”。
                if self.rng.chance(25) {
                    let (num, nil) = (self.arm(&[(&n, T::Int)], d), self.arm(&[], d));
                    format!("match {e} {{ Kind::Num({n}) => {num}, Kind::Nil => {nil}, _ => {{}} }} ")
                } else {
                    let arms = [format!("Kind::Nil => {}", self.arm(&[], d)), format!("Kind::Num({n}) => {}", self.arm(&[(&n, T::Int)], d)), format!("Kind::Name({s}) => {}", self.arm(&[(&s, T::Str)], d)), format!("Kind::Both({t}, {m}) => {}", self.arm(&[(&t, T::Str), (&m, T::Int)], d))];
                    format!("match {e} {{ {} }} ", arms.join(", "))
                }
            }
            27 | 28 => self.bytes(d),
            19 => self.related(d),
            26 => self.counted(d),
            21 | 22 => {
                // 收成数组。多出来就是 None。
                let (e, v, bail) = (self.expr(T::Lines, 2), self.fresh(), self.leave());
                let max = self.rng.pick(&["1", "2", "3", "8", "8", "64", "256"]);
                if self.rng.chance(20) {
                    // 两条路各收一回，合起来再拆。
                    let (c, other, o) = (self.expr(T::Bool, 1), self.expr(T::Lines, 2), self.fresh());
                    self.declare(&v, T::Strs, false, false);
                    return format!("let {o} = if {c} {{ ({e}).collect(max: {max}) }} else {{ ({other}).collect(max: {max}) }}; let Some({v}) = {o} else {{ {bail} }}; ");
                }
                self.declare(&v, T::Strs, false, false);
                format!("let Some({v}) = ({e}).collect(max: {max}) else {{ {bail} }}; ")
            }
            23 => {
                // 直接写出来的数组；有时两条路各写一个，个数一样。
                let ty = if self.rng.chance(60) { T::Strs } else { T::Nums };
                let item = if ty == T::Strs { T::Str } else { T::Int };
                let (n, v) = (1 + self.rng.below(4), self.fresh());
                let written = |g: &mut Gen| format!("[{}]", (0..n).map(|_| g.expr(item, 1)).collect::<Vec<_>>().join(", "));
                let e = if self.rng.chance(25) {
                    let c = self.expr(T::Bool, 1);
                    format!("if {c} {{ {} }} else {{ {} }}", written(self), written(self))
                } else {
                    written(self)
                };
                self.declare(&v, ty, false, false);
                format!("let {v} = {e}; ")
            }
            24 | 25 if self.has(T::Strs) || self.has(T::Nums) => self.indexed(d),
            20 => {
                // 从一个数走到它加上一点：两头的范围可以很宽，圈数只有那一点。
                let Some(lo) = self.steady() else { return String::new() };
                let (v, more) = (self.fresh(), self.rng.pick(&["0", "1", "5", "33"]));
                self.looped(&v, T::Int, &format!("{lo}..({lo} + {more})"), d)
            }
            0 | 1 => {
                let ty = TYPES[self.rng.below(if self.plain { 10 } else { TYPES.len() })];
                let (e, v) = (self.expr(ty, 3), self.fresh());
                self.declare(&v, ty, false, false);
                format!("let {v} = {e}; ")
            }
            2 => {
                let ty = [T::Int, T::Str, T::Bool, T::Lines, T::Int, T::Str, T::Kind, T::Tok][self.rng.below(if self.plain { 6 } else { 8 })];
                let (e, v) = (self.expr(ty, 2), self.fresh());
                self.declare(&v, ty, true, false);
                format!("let mut {v} = {e}; ")
            }
            3 | 4 => {
                let all: Vec<(String, T)> = self.vars.iter().filter(|v| v.mutable).map(|v| (v.name.clone(), v.ty)).collect();
                if all.is_empty() {
                    return String::new();
                }
                let (v, ty) = all[self.rng.below(all.len())].clone();
                if ty == T::Int && self.rng.chance(80) {
                    format!("{v} {} {}; ", self.rng.pick(&["+=", "+=", "-="]), self.expr(T::Int, 1))
                } else {
                    format!("{v} = {}; ", self.expr(ty, 2))
                }
            }
            5 | 6 => {
                let (e, v) = (self.expr(T::Bool, 3), self.block(d));
                if self.rng.chance(40) { format!("if {e} {v} else {} ", self.block(d)) } else { format!("if {e} {v} ") }
            }
            7 => {
                // 从文字里来的数：先限住再用。
                let (e, v, bail) = (self.expr(T::OptInt, 2), self.fresh(), self.leave());
                let (lo, hi) = (self.rng.pick(&["0", "1", "-3"]), self.rng.pick(&["9", "20", "64"]));
                let guarded = self.rng.chance(85);
                self.declare(&v, T::Int, false, !guarded);
                let guard = if guarded { format!("if {v} < {lo} || {hi} < {v} {{ {} }} ", self.leave()) } else { String::new() };
                format!("let Some({v}) = {e} else {{ {bail} }}; {guard}")
            }
            8 => {
                let (e, bail) = (self.expr(T::OptPair, 2), self.leave());
                let (a, b) = (self.fresh(), self.fresh());
                self.declare(&a, T::Str, false, false);
                self.declare(&b, T::Str, false, false);
                format!("let Some(({a}, {b})) = {e} else {{ {bail} }}; ")
            }
            9 if self.probe.is_none() => {
                let (f, v, bail) = (self.file(false), self.fresh(), self.leave());
                let max = self.rng.pick(&["1", "63", "64", "65", "200", "1K", "2000"]);
                self.declare(&v, T::Str, false, false);
                format!("let Ok({v}) = fs::read(\"{f}\", max: {max}) else {{ {bail} }}; ")
            }
            14 if self.probe.is_none() => {
                self.dir = true;
                let (v, bail) = (self.fresh(), self.leave());
                let max = self.rng.pick(&["1", "64", "200", "1K", "2000", "4K"]);
                self.declare(&v, T::Files, false, false);
                format!("let Ok({v}) = fs::read_dir(\"{DIR}\", max: {max}) else {{ {bail} }}; ")
            }
            15 | 16 if self.has(T::Files) => {
                let (e, v) = (self.expr(T::Files, 1), self.fresh());
                match self.rng.below(4) {
                    0 => self.looped(&v, T::File, &e, d),
                    1 => {
                        let (n, bail) = (self.expr(T::Int, 1), self.leave());
                        self.declare(&v, T::File, false, false);
                        format!("let Some({v}) = ({e}).nth({n}) else {{ {bail} }}; ")
                    }
                    2 => {
                        let mutable = self.rng.chance(50);
                        self.declare(&v, T::Files, mutable, false);
                        format!("let {}{v} = {e}; ", if mutable { "mut " } else { "" })
                    }
                    _ => {
                        let c = self.fresh();
                        self.looped_over(&[(&v, T::Str), (&c, T::Content)], &e, d, false)
                    }
                }
            }
            17 if self.has(T::File) => {
                let (e, a, b) = (self.expr(T::File, 1), self.fresh(), self.fresh());
                self.declare(&a, T::Str, false, false);
                self.declare(&b, T::Content, false, false);
                format!("let ({a}, {b}) = {e}; ")
            }
            17 | 18 if self.has(T::Content) => {
                let (e, v, bail) = (self.expr(T::Content, 1), self.fresh(), self.leave());
                self.declare(&v, T::Str, false, false);
                format!("let Ok({v}) = {e} else {{ {bail} }}; ")
            }
            10 => {
                let (v, hi) = (self.fresh(), self.expr(T::Int, 1));
                let lo = self.rng.pick(&["0", "0", "-2", "3"]);
                self.looped(&v, T::Int, &format!("{lo}..{hi}"), d)
            }
            _ => {
                let (ty, item) = [(T::Lines, T::Str), (T::Lines, T::Str), (T::Lines, T::Str), (T::Ports, T::Listener), (T::Procs, T::Proc)][self.rng.below(if self.probe.is_none() { 5 } else { 3 })];
                let (e, v) = (self.expr(ty, 2), self.fresh());
                self.looped(&v, item, &e, d)
            }
        }
    }

    /// 拿一个数组来用：按下标取（先看够不够长的、不看的、下标是算出来的）、一个一个走、按下标走。
    /// 不看就取、下标走过了头的那几种，除非长度本来就知道，两边都该拒。
    fn indexed(&mut self, depth: u32) -> String {
        let ty = if self.has(T::Strs) && (!self.has(T::Nums) || self.rng.chance(60)) { T::Strs } else { T::Nums };
        let item = if ty == T::Strs { T::Str } else { T::Int };
        let a = self.expr(ty, 0);
        let k = self.rng.pick(&["0", "0", "1", "2", "7", "255", "256"]);
        let x = self.fresh();
        match self.rng.below(12) {
            0..=2 => {
                let bail = self.leave();
                self.declare(&x, item, false, false);
                format!("if {a}.len() <= {k} {{ {bail} }} let {x} = {a}[{k}]; ")
            }
            // 长度先放进变量里：要靠“这个变量就是它的长度”。
            3 | 4 => {
                let (n, bail) = (self.fresh(), self.leave());
                self.declare(&x, item, false, false);
                format!("let {n} = {a}.len(); if {n} < {k} + 1 {{ {bail} }} let {x} = {a}[{k}]; ")
            }
            5 => {
                self.declare(&x, item, false, false);
                format!("let {x} = {a}[{k}]; ")
            }
            6 => {
                let i = self.expr(T::Int, 1);
                self.declare(&x, item, false, false);
                format!("let {x} = {a}[{i}]; ")
            }
            7 => self.looped(&x, item, &a, depth),
            _ => {
                let i = self.fresh();
                let (from, to) = [("0", ""), ("0", ""), ("0", ""), ("1", ""), ("0", " - 1"), ("0", " + 1"), ("-1", "")][self.rng.below(7)];
                let at = [i.clone(), i.clone(), i.clone(), format!("{i} + 1"), format!("{a}.len() - 1 - {i}"), format!("{i} - 1")][self.rng.below(6)].clone();
                let mark = self.vars.len();
                self.vars.push(Var { name: i.clone(), ty: T::Int, mutable: false, used: true, wild: false });
                self.declare(&x, item, false, false);
                self.loops += 1;
                let body = self.block(depth);
                self.loops -= 1;
                let rest = self.close(mark);
                format!("for {i} in {from}..{a}.len(){to} {{ let {x} = {a}[{at}]; {rest}{} ", &body[2..])
            }
        }
    }

    /// 按字节看一段文字：取一个字节（先看够不够长的、不看的、下标是算出来的）、按下标走一遍、切一段、
    /// 一边走一边记下位置再拿这个位置去取。不看就取、走过了头、位置记过了头的那几种，两边都该拒。
    fn bytes(&mut self, depth: u32) -> String {
        // 要一个不可变的文字变量；没有（或者偶尔）就先起一个。
        let found = if self.rng.chance(75) { self.fixed() } else { None };
        let (s, mut out) = match found {
            Some(s) => (s, String::new()),
            None => {
                let (e, v) = (self.expr(T::Str, 2), self.fresh());
                self.vars.push(Var { name: v.clone(), ty: T::Str, mutable: false, used: true, wild: false });
                (v.clone(), format!("let {v} = {e}; "))
            }
        };
        let k = self.rng.pick(&["0", "0", "1", "2", "7", "40", "100"]);
        let x = self.fresh();
        // 该拒的那几种（不看就取、下标是随便算出来的、走过了头）是少数：多了，放行的程序就剩不下多少，别的写法也跟着测得少了。
        out += &match self.rng.below(40) {
            0..=6 => {
                let bail = self.leave();
                self.declare(&x, T::Int, false, false);
                format!("if {s}.len() <= {k} {{ {bail} }} let {x} = {s}[{k}]; ")
            }
            // 长度先放进变量里：要靠“这个变量就是它的长度”。
            7..=10 => {
                let (n, bail) = (self.fresh(), self.leave());
                self.declare(&x, T::Int, false, false);
                format!("let {n} = {s}.len(); if {n} < {k} + 1 {{ {bail} }} let {x} = {s}[{k}]; ")
            }
            11 => {
                self.declare(&x, T::Int, false, false);
                format!("let {x} = {s}[{k}]; ")
            }
            12 => {
                let i = self.expr(T::Int, 1);
                self.declare(&x, T::Int, false, false);
                format!("let {x} = {s}[{i}]; ")
            }
            // 最后一个字节：长度减一，可能是 -1，先挡住（有时不挡）。
            13..=15 => {
                let n = self.fresh();
                // 挡的那一句只在真的要写进去的时候才造：它里面可能用到别的变量。
                let guard = if self.rng.chance(90) { format!("if {n} < 0 {{ {} }} ", self.leave()) } else { String::new() };
                self.declare(&x, T::Int, false, false);
                format!("let {n} = {s}.len() - 1; {guard}let {x} = {s}[{n}]; ")
            }
            // 切一段：从头切、切到尾、切中间；切出来的接着看。
            16..=23 => {
                let bail = self.leave();
                let (from, len) = [("0".to_string(), k.to_string()), (k.to_string(), format!("{s}.len() - {k}")), ("1".to_string(), format!("{s}.len() - 2")), (k.to_string(), "1".to_string()), (format!("{s}.len() - 1"), "1".to_string())][self.rng.below(5)].clone();
                self.declare(&x, T::Str, false, false);
                format!("let Some({x}) = {s}.substr({from}, {len}) else {{ {bail} }}; ")
            }
            // 一边走一边记下位置，后面的圈里拿它去取：靠循环不变式。记成 i + 1 的那一种该拒。
            24..=28 => {
                let (i, c) = (self.fresh(), self.fresh());
                let (lit, set) = (self.byte(), if self.rng.chance(90) { i.clone() } else { format!("{i} + 1") });
                let mark = self.vars.len();
                self.vars.push(Var { name: i.clone(), ty: T::Int, mutable: false, used: true, wild: false });
                self.declare(&x, T::Int, false, false);
                self.loops += 1;
                let body = self.block(depth);
                self.loops -= 1;
                let rest = self.close(mark);
                format!("let mut {c} = 0; for {i} in 0..{s}.len() {{ if {s}[{i}] == {lit} {{ {c} = {set}; }} let {x} = {s}[{c}]; {rest}{} ", &body[2..])
            }
            // 一个字节一个字节地走；先把长的挡住（有时不挡：那就照最长的算，是另一个守规矩的程序）。
            _ => {
                let i = self.fresh();
                let (from, to) = [("0", ""), ("0", ""), ("0", ""), ("0", ""), ("0", ""), ("0", ""), ("0", ""), ("1", ""), ("0", " - 1"), ("0", " + 1"), ("-1", "")][self.rng.below(11)];
                let at = match self.rng.below(10) {
                    0 => format!("{i} + 1"),
                    1 => format!("{s}.len() - 1 - {i}"),
                    2 => format!("{i} - 1"),
                    _ => i.clone(),
                };
                let guard = if self.rng.chance(60) { format!("if {s}.len() > {} {{ {} }} ", self.rng.pick(&["8", "16", "32"]), self.leave()) } else { String::new() };
                let mark = self.vars.len();
                self.vars.push(Var { name: i.clone(), ty: T::Int, mutable: false, used: true, wild: false });
                self.declare(&x, T::Int, false, false);
                self.loops += 1;
                let body = self.block(depth);
                self.loops -= 1;
                let rest = self.close(mark);
                format!("{guard}for {i} in {from}..{s}.len(){to} {{ let {x} = {s}[{at}]; {rest}{} ", &body[2..])
            }
        };
        out
    }

    /// 两个从文字里来的数：各自的范围很宽（有时根本没有），彼此却差不了多少。
    /// 后面拿它们走循环、算差：只看各自的范围算不出来，得靠“这个不比那个大多少”。
    fn related(&mut self, depth: u32) -> String {
        let (ea, eb) = (self.expr(T::OptInt, 2), self.expr(T::OptInt, 2));
        let (a, b) = (self.fresh(), self.fresh());
        let mut out = format!("let Some({a}) = {ea} else {{ {} }}; let Some({b}) = {eb} else {{ {} }}; ", self.leave(), self.leave());
        // 多数限在十亿以内；有的宽到两个一减就可能溢出；少数不限。
        let most = ["", "6000000000000000000", "6000000000000000000", "1000000000", "1000000000", "1000000000", "1000000000", "70000"][self.rng.below(8)];
        let wild = most.is_empty() || most.starts_with('6');
        if !most.is_empty() {
            out += &format!("if {a} < -{most} || {a} > {most} {{ {} }} ", self.leave());
        }
        let k = self.rng.pick(&["0", "1", "20", "64", "1000"]);
        out += &match self.rng.below(8) {
            0..=2 => format!("if {b} < {a} || {b} > {a} + {k} {{ {} }} ", self.leave()),
            3 => format!("if {a} > {b} {{ {} }} if {b} >= {a} + {k} + 1 {{ {} }} ", self.leave(), self.leave()),
            4 => format!("if {b} < {a} {{ {} }} if {b} - {k} > {a} {{ {} }} ", self.leave(), self.leave()),
            5 => format!("if !({a} <= {b} && {b} <= {k} + {a}) {{ {} }} ", self.leave()),
            6 => format!("if {a} != {b} {{ {} }} ", self.leave()),
            // 只说了一头：差多少是不知道的。
            _ => format!("if {b} < {a} {{ {} }} ", self.leave()),
        };
        self.declare(&a, T::Int, false, wild);
        self.declare(&b, T::Int, false, true);
        let v = self.fresh();
        out + &match self.rng.below(6) {
            0 | 1 => self.looped_over(&[(&v, T::Int)], &format!("{a}..{b}"), depth, true),
            2 => {
                self.declare(&v, T::Int, false, false);
                format!("let {v} = {b} - {a}; ")
            }
            3 => self.looped(&v, T::Int, &format!("0..({b} - {a})"), depth),
            4 => {
                self.declare(&v, T::Int, false, false);
                format!("let {v} = {a} - {b} + 7; ")
            }
            _ => String::new(),
        }
    }

    /// 可变的整数和别的数之间的关系。只看各自的范围算不出来，要靠“比过以后没有再赋值”“转了几圈它最多加了几”。
    /// 有几种是故意说过了头的（比完又加、加得比说的快、在循环外面比）：两边都该拒。
    /// 循环体里随便造的那几句，少数时候也看得见这个计数器，会给它赋别的值。
    fn counted(&mut self, depth: u32) -> String {
        let c = self.fresh();
        let arrays = self.has(T::Strs) || self.has(T::Nums);
        let (exposed, mut wild) = (self.rng.chance(15), false);
        let counter = |wild: bool| Var { name: c.clone(), ty: T::Int, mutable: true, used: true, wild };
        let text = match self.rng.below(15) {
            // 数到一个数为止：每次加之前都比过，所以出了循环它不比那个数大。比得松了、加得多了就不行。
            10 | 11 => {
                let k = self.rng.pick(&["3", "10", "100"]);
                let (cond, l, v) = (self.expr(T::Bool, 1), self.fresh(), self.fresh());
                let lines = self.expr(T::Lines, 2);
                let (guard, step) = [("<", "1"), ("<", "1"), ("<", "1"), ("<", "1"), ("<=", "1"), ("<", "2")][self.rng.below(6)];
                let mut first = if self.rng.chance(50) { format!("if {c} {guard} {k} && {cond} {{ {c} += {step}; }} ") } else { format!("if !({c} {guard} {k}) {{ break; }} if {cond} {{ {c} += {step}; }} ") };
                // 同一圈里再加一次、或者先减一次：前一处赋值把不变式作废了，后一处照样得说得成。
                match self.rng.below(16) {
                    0 => first = format!("{first}if {c} < {k} {{ {c} += 1; }} "),
                    1 => first = format!("if {cond} {{ {c} -= 1; }} {first}"),
                    2 => first = format!("{first}if {cond} {{ {c} += 1; }} "),
                    // 两支各有各的赋值：每一支末尾都说得成，出了 if 才说得成。
                    3 | 4 => first = format!("if {cond} {{ if {c} < {k} {{ {c} += 1; }} }} else {{ {c} = 0; }} "),
                    5 => first = format!("if {cond} {{ if {c} < {k} {{ {c} += 1; }} }} else {{ {c} += 1; }} "),
                    6 => first = format!("if {cond} {{ {c} = {k}; }} else if {c} < {k} {{ {c} += 1; }} "),
                    7 => first = format!("if {c} < {k} && {cond} {{ {c} += 1; }} else {{ {c} = 0; }} "),
                    // 加完就去下一圈：后面的代码看到的是没加过的样子。
                    8 => first = format!("if {cond} {{ if {c} < {k} {{ {c} += 1; }} continue; }} "),
                    9 => first = format!("if {cond} {{ {c} += 1; continue; }} "),
                    _ => {}
                }
                // 有时候在循环里面、赋值的后面就用。
                if self.rng.chance(35) {
                    first = format!("{first}if 1000 / ({k} + 1 - {c}) > 7 {{ }} ");
                }
                if exposed {
                    self.vars.push(counter(wild));
                }
                let body = self.after(&l, T::Str, &lines, &first, depth);
                self.declare(&v, T::Int, false, false);
                format!("let mut {c} = 0; {body}let {v} = 1000 / ({k} + 1 - {c}); ")
            }
            // 下标记着“上一个”：直接赋成循环变量，不比它大。赋成别的就不一定了。
            12 if arrays => {
                let ty = if self.has(T::Strs) && (!self.has(T::Nums) || self.rng.chance(60)) { T::Strs } else { T::Nums };
                let (a, i, cond) = (self.expr(ty, 0), self.fresh(), self.expr(T::Bool, 1));
                let to = [i.clone(), i.clone(), i.clone(), i.clone(), format!("{i} + 1"), "0".to_string(), format!("{i} - 1")][self.rng.below(7)].clone();
                if exposed {
                    self.vars.push(counter(wild));
                }
                let body = self.after(&i, T::Int, &format!("0..{a}.len()"), &format!("if {a}[{c}] == {a}[{i}] {{ }} if {cond} {{ {c} = {to}; }} "), depth);
                format!("let mut {c} = 0; {body}")
            }
            // 下标往前走，走之前看还有没有下一个：出了循环它还在数组里面。
            13 if arrays => {
                let ty = if self.has(T::Strs) && (!self.has(T::Nums) || self.rng.chance(60)) { T::Strs } else { T::Nums };
                let (a, l, cond) = (self.expr(ty, 0), self.fresh(), self.expr(T::Bool, 1));
                let lines = self.expr(T::Lines, 2);
                let ahead = self.rng.pick(&["1", "1", "1", "1", "0"]);
                if exposed {
                    self.vars.push(counter(wild));
                }
                let body = self.after(&l, T::Str, &lines, &format!("if {c} + {ahead} < {a}.len() && {cond} {{ {c} += 1; }} "), depth);
                format!("let mut {c} = 0; if {a}.len() > 0 {{ {body}if {a}[{c}] == {a}[0] {{ }} }} ")
            }
            // 先比过再拿来当圈数；中间有时又给它赋了值。
            0 | 1 => {
                let (e, i) = (self.expr(T::Int, 2), self.fresh());
                let hi = self.rng.pick(&["9", "50", "1000"]);
                let between = match self.rng.below(12) {
                    0 => format!("{c} += 1; "),
                    1 => format!("{c} -= 1; "),
                    2 => format!("if {c} > 3 {{ {c} = 2; }} "),
                    _ => String::new(),
                };
                wild = true;
                if exposed {
                    self.vars.push(counter(wild));
                }
                let body = self.after(&i, T::Int, &format!("0..{c}"), "", depth);
                format!("let mut {c} = {e}; if {c} > 0 && {c} <= {hi} {{ {between}{body}}} ")
            }
            // 数组的下标是个计数器。
            2..=5 if arrays => {
                let ty = if self.has(T::Strs) && (!self.has(T::Nums) || self.rng.chance(60)) { T::Strs } else { T::Nums };
                let (a, i) = (self.expr(ty, 0), self.fresh());
                if exposed {
                    self.vars.push(counter(wild));
                }
                let step = self.rng.pick(&["1", "1", "1", "1", "1", "1", "2"]);
                let same = format!("{a}[{c}] == {a}[{c}]");
                let out = match self.rng.below(12) {
                    // 每次用之前都比。
                    0 | 1 | 4..=6 => {
                        let lines = self.expr(T::Lines, 2);
                        self.after(&i, T::Str, &lines, &format!("if {c} < {a}.len() {{ if {same} {{ {c} += {step}; }} }} "), depth)
                    }
                    // 比完先加了再用。
                    2 => {
                        let lines = self.expr(T::Lines, 2);
                        self.after(&i, T::Str, &lines, &format!("if {c} < {a}.len() {{ {c} += 1; if {same} {{ }} }} "), depth)
                    }
                    // 在循环外面比。
                    3 => {
                        let lines = self.expr(T::Lines, 2);
                        let body = self.after(&i, T::Str, &lines, &format!("if {same} {{ {c} += {step}; }} "), depth);
                        format!("if {c} < {a}.len() {{ {body}}} ")
                    }
                    // 不比：转一圈最多加一，所以不比循环变量大。加得快了就不行。
                    _ => {
                        let cond = self.expr(T::Bool, 1);
                        self.after(&i, T::Int, &format!("0..{a}.len()"), &format!("if {same} && {cond} {{ {c} += {step}; }} "), depth)
                    }
                };
                format!("let mut {c} = 0; {out}")
            }
            // 数数：出了循环（或者在循环里、加之前）拿它和圈数比。
            _ => {
                let n = if self.rng.chance(30) { self.steady() } else { None }.unwrap_or_else(|| self.rng.pick(&["3", "10", "100"]).to_string());
                let (step, slack) = (self.rng.pick(&["1", "1", "1", "1", "1", "1", "2", "3"]), self.rng.pick(&["1", "1", "1", "2", "3"]));
                let lo = self.rng.pick(&["0", "0", "0", "0", "0", "0", "0", "0", "1", "-2"]);
                let (cond, i, v) = (self.expr(T::Bool, 1), self.fresh(), self.fresh());
                let start = self.rng.pick(&["0", "0", "0", "0", "0", "0", "0", "1"]);
                if exposed {
                    self.vars.push(counter(wild));
                }
                let inside = self.rng.chance(30);
                let first = if inside { format!("if 1000 / ({slack} * {i} - {c} + 1) > 3 && {cond} {{ {c} += {step}; }} ") } else { format!("if {cond} {{ {c} += {step}; }} ") };
                let mut out = format!("let mut {c} = {start}; {}", self.after(&i, T::Int, &format!("{lo}..{n}"), &first, depth));
                if !inside {
                    self.declare(&v, T::Int, false, false);
                    out += &format!("let {v} = 1000 / ({slack} * {n} - {c} + 1); ");
                }
                out
            }
        };
        if !exposed {
            self.vars.push(counter(wild));
        }
        text
    }

    /// 一个循环：循环体最前面先放 `first`，后面是随便造的几句。
    fn after(&mut self, v: &str, item: T, over: &str, first: &str, depth: u32) -> String {
        let mark = self.vars.len();
        let used = first.contains(&format!(" {v} "));
        self.vars.push(Var { name: v.into(), ty: item, mutable: false, used, wild: false });
        self.loops += 1;
        let body = self.block(depth);
        self.loops -= 1;
        let rest = self.close(mark);
        format!("for {v} in {over} {{ {first}{rest}{} ", &body[2..])
    }

    fn looped(&mut self, v: &str, item: T, over: &str, depth: u32) -> String {
        self.looped_over(&[(v, item)], over, depth, false)
    }

    fn looped_over(&mut self, vars: &[(&str, T)], over: &str, depth: u32, wild: bool) -> String {
        let mark = self.vars.len();
        vars.iter().for_each(|(v, item)| self.declare(v, *item, false, wild));
        let names: Vec<&str> = vars.iter().map(|(v, _)| *v).collect();
        let v = if let [one] = names[..] { one.to_string() } else { format!("({})", names.join(", ")) };
        self.loops += 1;
        let body = self.block(depth);
        self.loops -= 1;
        let rest = self.close(mark);
        // 没用过的循环变量，在循环体的最前面用一下。
        format!("for {v} in {over} {{ {rest}{} ", &body[2..])
    }

    fn new(seed: u64) -> Gen {
        let mut g = Gen { probe: None, outside: false, answers: Vec::new(), helpers: Vec::new(), rng: Rng(seed | 1), vars: Vec::new(), count: 0, loops: 0, reads: [false; 3], stats: [false; 3], dir: false, ports: false, procs: false, fix: false, acts: [None; 3], held: Vec::new(), once: 0, frugal: false, plain: false, buffers: false, caps: Vec::new(), recursion: false };
        g.plain = g.rng.chance(33);
        (0..20).for_each(|_| _ = g.rng.below(2));
        g
    }

    /// 一个探针：两段文字进去，`name` 当名字。各最长多少字节也给出来。
    #[allow(dead_code)]
    pub fn probe(seed: u64, name: &str) -> (String, [usize; 2]) {
        Gen::probe_with(seed, name, true)
    }

    /// 同上，但不问外面的代码要东西：一条公理也不用。
    #[allow(dead_code)]
    pub fn pure_probe(seed: u64, name: &str) -> (String, [usize; 2]) {
        Gen::probe_with(seed, name, false)
    }

    #[allow(dead_code)]
    fn probe_with(seed: u64, name: &str, outside: bool) -> (String, [usize; 2]) {
        let mut g = Gen::new(seed);
        g.outside = outside;
        g.buffers = g.rng.chance(60);
        g.recursion = g.rng.chance(50);
        let helpers = g.helpers();
        let (ty, ret) = DATA[g.datum()];
        let max = [0; 2].map(|_| [1, 3, 64, 65, 200][g.rng.below(5)]);
        g.probe = Some(ty);
        g.declare("p", T::Str, false, false);
        g.declare("q", T::Str, false, false);
        // 往外面给的缓冲区里写（S26）：用缓冲区的探针里一半有。用法和自己声明的一样，只是进来就有。
        let mut outs = String::new();
        if g.buffers && g.rng.chance(50) {
            for _ in 0..1 + g.rng.below(2) {
                let (v, ty, cap) = (g.fresh(), [T::ByteBuf, T::ByteBuf, T::IntBuf, T::StrBuf, T::KindBuf][g.rng.below(if g.plain { 4 } else { 5 })], [1u32, 2, 3, 4, 7, 8, 13, 64, 4096][g.rng.below(9)]);
                outs += &format!(", {v}: &mut [{}; max {cap}]", item_text(ty));
                g.declare(&v, ty, false, false);
                g.caps.push((v, cap));
            }
        }
        let mut body = String::new();
        for _ in 0..2 + g.rng.below(5) {
            body += &g.stmt(3);
        }
        body += &g.call_the_rest();
        let last = g.finding();
        body += &g.close(0);
        let main = format!("probe {name}(p: Str max {}, q: Str max {}{outs}) -> {ret} budget steps 1 total {{ {body}{last} }}", max[0], max[1]);
        let text = g.mark(helpers.concat(), main).generic();
        // 用到的公理，声明补在最后。
        let axioms: String = AXIOMS.iter().filter(|(name, _)| text.contains(&format!("{name}("))).map(|(_, decl)| *decl).collect();
        (format!("{text} {axioms}"), max)
    }

    #[allow(dead_code)]
    pub fn program(seed: u64) -> String {
        Gen::marked(seed).generic()
    }

    /// 同 [`Gen::program`]，调用泛型函数的地方还带着记号：可以出泛型的和手写的两种写法。
    #[allow(dead_code)]
    pub fn marked(seed: u64) -> Marked {
        let mut g = Gen::new(seed);
        let helpers = g.helpers();
        let main = g.check();
        g.mark(helpers.concat(), main)
    }

    /// 同一个程序的两种写法：函数都写在程序文件里的（和 [`Gen::program`] 给的一字不差），和把函数分到几个模块里的。
    /// 后一种给出（各个模块的名字和源文本，程序文件）。没有造出函数的时候模块是空的，两种写法一样。
    ///
    /// 函数照造出来的先后切成几段，前面的每一段是一个模块（`m0`、`m1`……），最后一段有时留在程序文件里。
    /// 后造的只调用先造的，所以引入都是往前指的；每个文件只引入它真的调用了的。
    ///
    /// 用到了泛型函数的话，它们的定义另放在模块 `gx` 里，哪个文件用到了就引入。
    #[allow(dead_code)]
    pub fn split(seed: u64) -> (String, Vec<(String, String)>, String) {
        let mut g = Gen::new(seed);
        let helpers = g.helpers();
        let main = g.check();
        let marked = g.mark(helpers.concat(), main.clone());
        let flat = marked.generic();
        let plain = |text: &str| Marked { text: text.to_string(), front: true, own: (true, false) }.body(false);
        let (helpers, main): (Vec<String>, String) = (helpers.iter().map(|h| plain(h)).collect(), plain(&main));
        let carriers = marked.names();
        // 每个函数放在第几段。
        let mut group = Vec::new();
        for k in 0..helpers.len() {
            let last = group.last().copied().unwrap_or(0);
            group.push(if k > 0 && g.rng.chance(40) { last + 1 } else { last });
        }
        let groups = group.last().map_or(0, |g| g + 1);
        // 最后一段留不留在程序文件里。
        let modules = if groups > 0 && g.rng.chance(40) { groups - 1 } else { groups };
        let text_of = |i: usize| -> String { (0..helpers.len()).filter(|k| group[*k] == i).map(|k| helpers[k].as_str()).collect() };
        // 这段文字调用了前面哪些模块里的哪些函数。
        let uses = |text: &str, before: usize| -> String {
            (0..before)
                .filter_map(|j| {
                    let names: Vec<String> = (0..helpers.len()).filter(|k| group[*k] == j && text.contains(&format!("f{k}("))).map(|k| format!("f{k}")).collect();
                    (!names.is_empty()).then(|| format!("use m{j}::{{{}}};\n", names.join(", ")))
                })
                .collect()
        };
        // 这段文字用到了哪些泛型函数。
        let generic = |text: &str| -> String {
            let names: Vec<&str> = carriers.iter().copied().filter(|name| text.contains(&format!("{name}("))).collect();
            if names.is_empty() { String::new() } else { format!("use gx::{{{}}};\n", names.join(", ")) }
        };
        // 这段文字提到了哪些自己定义的类型：它们的定义另放在模块 `tx` 里，哪个文件提到了就引入。
        let typed = |text: &str| -> String {
            let names = named(text);
            if names.is_empty() { String::new() } else { format!("use tx::{{{}}};\n", names.join(", ")) }
        };
        let mut files: Vec<(String, String)> = (0..modules).map(|i| (format!("m{i}"), format!("{}{}{}{}", generic(&text_of(i)), uses(&text_of(i), i), typed(&text_of(i)), text_of(i)))).collect();
        if !carriers.is_empty() {
            files.push(("gx".into(), marked.carriers()));
        }
        if !marked.types().is_empty() {
            files.push(("tx".into(), marked.types()));
        }
        let own = if modules < groups { g.place(text_of(modules), main) } else { main };
        (flat, files, format!("{}{}{}{own}", generic(&own), uses(&own, modules), typed(&own)))
    }

    /// 一项检查的源文本；前面造的函数都会被调用到。八个里有一个是修复：对一到三个文件各动一次手，夹在别的话中间。
    fn check(&mut self) -> String {
        let before = self.clone();
        let text = self.main();
        if self.once <= MAX_ONCE {
            return text;
        }
        // 包着留下来的回执，每一处离开都要拆开一遍，放回执的变量就超过了上限：照原样重造一遍，这一次回执都当场拆开。
        *self = before;
        self.frugal = true;
        let text = self.main();
        assert!(self.once <= MAX_ONCE);
        text
    }

    fn main(&mut self) -> String {
        let g = self;
        let mut body = String::new();
        g.fix = g.rng.chance(12);
        let count = 2 + g.rng.below(5);
        // 第 i 个文件的那一次动手，排在第几句话前面（排到最后的放在所有话后面）。
        let mut acts: Vec<(usize, usize)> = Vec::new();
        if g.fix {
            let first = g.rng.below(FILES.len());
            for k in 0..1 + g.rng.below(FILES.len()) {
                acts.push(((first + k) % FILES.len(), g.rng.below(count + 1)));
            }
        }
        for at in 0..=count {
            for (i, _) in acts.clone().into_iter().filter(|(_, when)| *when == at) {
                body += &g.act(i);
            }
            if at < count {
                body += &g.stmt(3);
            }
        }
        body += &g.call_the_rest();
        body += &g.close(0);
        body += &g.finding();
        let mut contract = String::new();
        for (i, f) in FILES.iter().enumerate() {
            match (g.reads[i], g.stats[i]) {
                (true, _) => contract += &format!("reads \"{f}\" "),
                (false, true) => contract += &format!("stats \"{f}\" "),
                _ => {}
            }
        }
        if g.dir {
            contract += &format!("reads \"{DIR}\" ");
        }
        contract += if g.ports { "sees ports " } else { "" };
        contract += if g.procs { "sees procs " } else { "" };
        if g.fix {
            for (word, demote) in [("tightens", false), ("demotes", true)] {
                let paths: Vec<String> = FILES.iter().enumerate().filter(|(i, _)| g.acts[*i] == Some(demote)).map(|(_, f)| format!("\"{f}\"")).collect();
                if !paths.is_empty() {
                    contract += &format!("{word} {} ", paths.join(", "));
                }
            }
            return format!("fix t() -> Outcome {contract}budget steps 1 total {{ {body} }}");
        }
        format!("check t() -> Finding {contract}budget steps 1 total {{ {body} }}")
    }
}
