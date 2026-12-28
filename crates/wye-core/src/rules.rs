//! 契约里的路径、结论里的文字要守的规矩。
//!
//! 这两样东西都会原样显示给人看：路径显示在确认卡片上，结论显示在检查结果里。
//! 所以规矩只有一个目的：**人看到的，就是程序实际用的**。能让两者对不上的写法一律不收。
//!
//! 前端用它报错；几丁用同一份规矩再核对一遍。

/// 一个路径最多这么多字节。
pub const MAX_PATH: usize = 200;
/// 一份契约里最多这么多个路径（`reads`、`stats`、`tightens`、`demotes` 合起来）。
pub const MAX_PATHS: usize = 8;
/// 结论的说明最多这么多个字。
pub const MAX_MESSAGE: usize = 120;
/// 一项检查最多能给出这么多种结论（“没有发现问题”也算一种）。
///
/// 一项检查能带出节点的信息只有“走到了哪一种结论”。种数有上限，带出去的信息量就有上限：8 种是 3 比特。
pub const MAX_OUTCOMES: usize = 8;

/// 检查的名字最多这么多字节。
pub const MAX_NAME: usize = 64;

/// 一个程序最多自己定义这么多个函数。
pub const MAX_FUNCS: usize = 32;

/// 一条关系、一条理由里最多这么多项。
pub const MAX_TERMS: usize = 16;
/// 函数的 `requires`、`ensures` 里各最多这么多条关系。
pub const MAX_RELS: usize = 16;
/// 一个程序最多带这么多条理由。
pub const MAX_PROOFS: usize = 4096;
/// 一个程序最多带这么多条不变式。
pub const MAX_INVARIANTS: usize = 1024;
/// 理由里“用到第几条”的编号，最高这一位是 1 的，说的不是记下的关系，是不变式表里的第几条（去掉这一位就是它的编号）。
pub const HELD: u32 = 1 << 31;
/// 一个数组最多这么多个成员。
pub const MAX_ARRAY: u32 = 256;
/// 一个缓冲区（放在可变变量里、能往里加东西的数组）最多多少个成员。只有探针能用，不下发到节点。
pub const MAX_BUFFER: u32 = 1 << 20;
/// 一个探针最多往这么多个外面给的缓冲区里写（参数 `out: &mut [Byte; max N]`）。
pub const MAX_OUTS: usize = 4;
/// 一项修复里，要恰好用一次的变量（回执、结论，和装着它们的 `Option`、`Result`）最多这么多个。
/// 核对“每条路上恰好交代一次”时，每个这样的变量占一位。
pub const MAX_ONCE: usize = 64;
/// 一个探针最多用这么多条公理。
pub const MAX_AXIOMS: usize = 8;
/// 公理调用一次最多记这么多步。
pub const MAX_AXIOM_STEPS: u64 = 1_000_000;
/// 调用自己的函数，深度那个参数最大这么大（最小是 0）：同一时刻最多有这么多加一层在跑。
/// 执行的一方照它留栈，所以不能大。只有探针能用，不下发到节点。
pub const MAX_RECUR_DEPTH: i64 = 64;
/// 调用自己的函数，从外面调用一次，函数体最多走这么多遍（`calls N` 里的 N 最大这么大）。
pub const MAX_RECUR_CALLS: u64 = 1 << 20;

/// 哪里不合规矩，怎么改。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Problem {
    pub msg: String,
    pub hint: String,
}

fn problem(msg: impl Into<String>, hint: impl Into<String>) -> Problem {
    Problem { msg: msg.into(), hint: hint.into() }
}

/// 公理的名字：外面的代码就是照着它找的，所以只有一种写法——小写字母开头，只有小写字母、数字和下划线。
pub fn axiom_name(name: &str) -> Result<(), Problem> {
    let plain = name.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_');
    if name.len() > MAX_NAME {
        return Err(problem(format!("公理的名字太长：{} 字节，最多 {MAX_NAME}", name.len()), "换一个短一点的名字"));
    }
    if !plain || !name.starts_with(|c: char| c.is_ascii_lowercase()) {
        return Err(problem(format!("公理的名字 `{name}` 里只能有小写字母、数字和下划线，用小写字母开头"), "外面的代码是照着这个名字找的，所以名字只有一种写法。比如 parse_ip、crc32"));
    }
    Ok(())
}

/// 给人看的字符名：看不见的字符印成 U+XXXX。
fn show(c: char) -> String {
    if c.is_control() || c.is_whitespace() || invisible(c) {
        format!("U+{:04X}", c as u32)
    } else {
        format!("`{c}`")
    }
}

/// 不占地方、却能改变一段文字看起来的样子的字符：零宽字符、改变文字方向的字符等。
fn invisible(c: char) -> bool {
    matches!(c, '\u{00AD}' | '\u{061C}' | '\u{180E}' | '\u{200B}'..='\u{200F}' | '\u{2028}'..='\u{202E}' | '\u{2060}'..='\u{206F}' | '\u{FEFF}' | '\u{FFF9}'..='\u{FFFB}' | '\u{E0000}'..='\u{E007F}')
}

const PATH_CHARS: &str = "路径里只能有英文字母、数字和 / . _ - + @ : , =";

/// 路径要写成唯一的、写全了的样子：同一个文件只有一种写法，契约上写的就是实际看的。
pub fn path(p: &str) -> Result<(), Problem> {
    if p.is_empty() {
        return Err(problem("路径是空的", "写明要看哪个文件，比如 \"/etc/ssh/sshd_config\""));
    }
    if !p.starts_with('/') {
        return Err(problem(format!("路径 `{p}` 要从 / 开始写全"), "检查没有“当前目录”。写成 \"/etc/ssh/sshd_config\" 这样"));
    }
    if p.len() > MAX_PATH {
        return Err(problem(format!("路径太长：{} 字节，最多 {MAX_PATH}", p.len()), "检查看的是一个确定的文件，路径不该这么长"));
    }
    if let Some(c) = p.chars().find(|c| !(c.is_ascii_alphanumeric() || "/._-+@:,=".contains(*c))) {
        let hint = match c {
            '*' | '?' | '[' | ']' | '{' | '}' => format!("不能用通配符：要看哪个文件，就写明哪个文件。{PATH_CHARS}"),
            '\\' => format!("路径用 / 分隔。{PATH_CHARS}"),
            _ => format!("{PATH_CHARS}。契约是给人看的，空格、引号、长得像的字符、看不见的字符都会让人看错"),
        };
        return Err(problem(format!("路径里不能有 {}", show(c)), hint));
    }
    if p == "/" {
        return Err(problem("路径不能是根目录", "检查看的是文件，写明是哪一个"));
    }
    if p.ends_with('/') {
        return Err(problem(format!("路径 `{p}` 不能以 / 结尾"), "结尾的 / 表示整个目录：只有 reads 和 fs::read_dir 能这样写。要看的是一个文件，就去掉最后的 /"));
    }
    for seg in p[1..].split('/') {
        match seg {
            "" => return Err(problem(format!("路径 `{p}` 里有连着的两个 /"), "只写一个 /：同一个文件只能有一种写法")),
            ".." | "." => return Err(problem(format!("路径里不能有 `{seg}`"), "直接写最终的那个路径。绕一下会让契约上写的和实际看的不像是同一个地方")),
            _ => {}
        }
    }
    Ok(())
}

/// 目录的写法：以一个 / 结尾，前面的部分和文件路径同一套规矩。结尾的 / 让人一眼看得出这是整个目录。
pub fn dir(p: &str) -> Result<(), Problem> {
    match p.strip_suffix('/') {
        Some(rest) => path(if rest.is_empty() { p } else { rest }),
        None => Err(problem(format!("目录 `{p}` 要以 / 结尾"), format!("写成 \"{p}/\"。契约里和这里都要带着结尾的 /，人才看得出要读的是整个目录"))),
    }
}

/// 写在契约 `reads` 里的：一个文件，或者以 / 结尾的一个目录。
pub fn readable(p: &str) -> Result<(), Problem> {
    if p.len() > 1 && p.ends_with('/') {
        dir(p)
    } else {
        path(p)
    }
}

/// 检查的名字：小写字母或下划线开头，只有英文字母、数字、下划线，不太长。它显示在卡片的第一行。
pub fn name(n: &str) -> Result<(), Problem> {
    const HINT: &str = "用小写英文字母、数字、下划线，比如 ssh_password_login";
    if n.len() > MAX_NAME {
        return Err(problem(format!("检查的名字太长：{} 个字符，最多 {MAX_NAME}", n.len()), HINT));
    }
    if !n.starts_with(|c: char| c.is_ascii_lowercase() || c == '_') || !n.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
        return Err(problem("检查的名字不合规矩", HINT));
    }
    Ok(())
}

/// 结论的说明是一句普通的话：不空、不长、没有看不见的字符。
pub fn message(m: &str) -> Result<(), Problem> {
    const HINT: &str = "这句话会原样显示给管理员。只写一行普通的文字，不要换行、控制字符和改变文字方向的字符";
    if m.trim().is_empty() {
        return Err(problem("结论的说明不能是空的", "写一句话说明查到了什么，比如 Finding::hit(\"sshd 允许密码登录\")"));
    }
    let count = m.chars().count();
    if count > MAX_MESSAGE {
        return Err(problem(format!("结论的说明太长：{count} 个字，最多 {MAX_MESSAGE}"), "一句话说清查到了什么就行"));
    }
    if let Some(c) = m.chars().find(|c| c.is_control() || invisible(*c)) {
        return Err(problem(format!("结论的说明里有看不见的字符 {}", show(c)), HINT));
    }
    if m.trim() != m {
        return Err(problem("结论的说明两头不要留空格", HINT));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_path_has_exactly_one_spelling() {
        for good in ["/etc/ssh/sshd_config", "/etc/ld.so.preload", "/etc/shadow", "/var/log/auth.log", "/etc/cron.d/0hourly", "/opt/app-1/conf/a+b@c:d,e=f", "/etc/.hidden", "/etc/a..b", "/etc/..."] {
            assert_eq!(path(good), Ok(()), "{good}");
        }
        for (bad, why) in [
            ("", "空的"),
            ("etc/passwd", "从 / 开始"),
            ("./etc/passwd", "从 / 开始"),
            ("~/.ssh/id_rsa", "从 / 开始"),
            ("C:\\Windows", "从 / 开始"),
            ("/", "根目录"),
            ("/etc/", "以 / 结尾"),
            ("/etc//passwd", "连着的两个 /"),
            ("//etc/passwd", "连着的两个 /"),
            ("/etc/../root/.ssh/id_rsa", "`..`"),
            ("/etc/ssh/..", "`..`"),
            ("/etc/./passwd", "`.`"),
            ("/etc/*.conf", "`*`"),
            ("/etc/passw?", "`?`"),
            ("/etc/[a-z]", "`[`"),
            ("/etc/{a,b}", "`{`"),
            ("/etc\\passwd", "`\\`"),
            ("/etc/my file", "U+0020"),
            ("/etc/pass\nwd", "U+000A"),
            ("/etc/pass\0wd", "U+0000"),
            ("/etc/passwd\u{202e}", "U+202E"),
            ("/etc/p\u{0430}sswd", "`\u{0430}`"), // 西里尔字母 а，长得和拉丁字母 a 一样
            ("/etc/密码", "`密`"),
            ("/etc/a\"b", "`\"`"),
            ("/etc/$HOME", "`$`"),
            ("/etc/a;b", "`;`"),
            ("/proc/self/fd/%2e", "`%`"),
        ] {
            let p = path(bad).expect_err(bad);
            assert!(p.msg.contains(why), "{bad:?}: {}", p.msg);
            assert!(!p.hint.is_empty());
        }
        let long = format!("/etc/{}", "a".repeat(MAX_PATH));
        assert!(path(&long).unwrap_err().msg.contains("太长"));
        assert_eq!(path(&long[..MAX_PATH]), Ok(()));
    }

    #[test]
    fn a_directory_ends_with_one_slash() {
        for good in ["/etc/", "/etc/ssh/sshd_config.d/", "/etc/cron.d/"] {
            assert_eq!((dir(good), readable(good)), (Ok(()), Ok(())), "{good}");
        }
        for (bad, why) in [("/etc/cron.d", "以 / 结尾"), ("/", "根目录"), ("//", "根目录"), ("/etc//", "以 / 结尾"), ("/etc/../", "`..`"), ("/etc/*/", "`*`"), ("etc/", "从 / 开始"), ("", "以 / 结尾")] {
            let p = dir(bad).expect_err(bad);
            assert!(p.msg.contains(why), "{bad:?}: {}", p.msg);
        }
        assert_eq!(readable("/etc/passwd"), Ok(()));
        for bad in ["/", "//", "/etc//", "/etc/../", ""] {
            assert!(readable(bad).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn a_name_is_a_short_plain_word() {
        for good in ["a", "_x", "ssh_password_login", "uid0", "camelCase", &"a".repeat(MAX_NAME)] {
            assert_eq!(name(good), Ok(()), "{good}");
        }
        for bad in ["", "Abc", "0day", "a-b", "a b", "检查", "a\u{202e}b", &"a".repeat(MAX_NAME + 1)] {
            assert!(name(bad).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn a_message_is_one_plain_line() {
        for good in ["sshd 允许密码登录", "UID 为 0 的账户不止一个", "x", "/etc/shadow 能被属主以外的用户读（权限位 044）"] {
            assert_eq!(message(good), Ok(()), "{good}");
        }
        for (bad, why) in [
            ("", "空的"),
            ("   ", "空的"),
            ("第一行\n第二行", "U+000A"),
            ("a\tb", "U+0009"),
            ("a\0b", "U+0000"),
            ("没有问题\u{202e}题问有", "U+202E"),
            ("a\u{200b}b", "U+200B"),
            ("\u{feff}a", "U+FEFF"),
            (" 前面有空格", "两头"),
            ("后面有空格 ", "两头"),
        ] {
            let p = message(bad).expect_err(bad);
            assert!(p.msg.contains(why), "{bad:?}: {}", p.msg);
        }
        assert!(message(&"字".repeat(MAX_MESSAGE + 1)).unwrap_err().msg.contains("太长"));
        assert_eq!(message(&"字".repeat(MAX_MESSAGE)), Ok(()));
    }
}
