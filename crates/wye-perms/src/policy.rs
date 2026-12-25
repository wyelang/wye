//! 政策：某个场合只允许多宽的契约。
//!
//! 语言本身不管“这个文件该不该让人看”，它只保证程序不超出契约。该不该，是用它的那个场合的事：
//! 比如只让检查看几个目录之下的文件、只让修复改某个目录之下的文件。
//!
//! 政策**只看契约，不看程序**（[`Policy::check`] 的参数里就没有程序）。
//! 这是权限检查换来的：程序不会超出契约，所以管住契约就管住了程序。
//!
//! 没写进政策的都不允许。

use wye_core::ir::{At, Contract};
use wye_core::rules;
use wye_syntax::{Diag, Span};

#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Policy {
    /// 这份政策是谁的，报错里用。比如“示例”。
    pub name: String,
    /// 可以读内容的范围。以 `/` 结尾的是整个目录（含子目录），否则是单个文件。
    pub reads: Vec<String>,
    /// 可以看属性的范围。能读内容的范围自动算在内。
    pub stats: Vec<String>,
    /// 修复可以改（去掉“其他用户可写”）的范围。不写就是什么都不许改。
    pub tightens: Vec<String>,
    /// 修复可以去掉 SUID、SGID 位的范围。不写就是哪个文件的都不许去。
    pub demotes: Vec<String>,
    pub ports: bool,
    pub procs: bool,
    /// 契约里的步数预算最多写到多少。
    pub max_steps: Option<u64>,
    /// 契约里的内存预算最多写到多少。
    pub max_bytes: Option<u64>,
}

fn span(at: At) -> Span {
    Span { start: at.start, end: at.end }
}

fn covers(scopes: &[String], path: &str) -> bool {
    scopes.iter().any(|s| if s.ends_with('/') { path.starts_with(s.as_str()) } else { path == s })
}

impl Policy {
    fn who(&self) -> String {
        if self.name.is_empty() {
            "这份政策".to_string()
        } else {
            format!("{}的政策", self.name)
        }
    }

    /// 这份契约在不在政策允许的范围里。
    ///
    /// 路径都是写全了的唯一写法（权限检查保证），所以按前缀比就是对的：没有 `..` 可以绕出去。
    pub fn check(&self, contract: &Contract) -> Result<(), Diag> {
        let who = self.who();
        let scope = |scopes: &[&String]| scopes.iter().map(|s| s.as_str()).collect::<Vec<_>>().join("、");
        for g in &contract.reads {
            if !covers(&self.reads, &g.path) {
                let hint = if self.reads.is_empty() { format!("{who}不允许读任何文件的内容") } else { format!("允许读的范围：{}（以 / 结尾的是整个目录）", scope(&self.reads.iter().collect::<Vec<_>>())) };
                return Err(Diag::new(span(g.at), format!("{who}不允许读 \"{}\"", g.path)).hint(hint));
            }
        }
        for g in &contract.stats {
            if !covers(&self.stats, &g.path) && !covers(&self.reads, &g.path) {
                let all: Vec<&String> = self.stats.iter().chain(self.reads.iter().filter(|r| !self.stats.contains(r))).collect();
                let hint = if all.is_empty() { format!("{who}不允许看任何文件") } else { format!("允许看的范围：{}（以 / 结尾的是整个目录）", scope(&all)) };
                return Err(Diag::new(span(g.at), format!("{who}不允许看 \"{}\"", g.path)).hint(hint));
            }
        }
        for g in &contract.tightens {
            if !covers(&self.tightens, &g.path) {
                let hint = if self.tightens.is_empty() { format!("{who}不允许改任何东西") } else { format!("允许改的范围：{}（以 / 结尾的是整个目录）", scope(&self.tightens.iter().collect::<Vec<_>>())) };
                return Err(Diag::new(span(g.at), format!("{who}不允许改 \"{}\"", g.path)).hint(hint));
            }
        }
        for g in &contract.demotes {
            if !covers(&self.demotes, &g.path) {
                let hint = if self.demotes.is_empty() { format!("{who}不允许去掉任何文件的 SUID、SGID 位") } else { format!("允许去掉 SUID、SGID 位的范围：{}（以 / 结尾的是整个目录）", scope(&self.demotes.iter().collect::<Vec<_>>())) };
                return Err(Diag::new(span(g.at), format!("{who}不允许去掉 \"{}\" 的 SUID、SGID 位", g.path)).hint(hint));
            }
        }
        if let (Some(at), false) = (contract.ports, self.ports) {
            return Err(Diag::new(span(at), format!("{who}不允许看监听端口表")));
        }
        if let (Some(at), false) = (contract.procs, self.procs) {
            return Err(Diag::new(span(at), format!("{who}不允许看进程表")));
        }
        if let (Some(limit), Some(max)) = (contract.steps, self.max_steps) {
            if limit.value > max {
                return Err(Diag::new(span(limit.at), format!("{who}最多允许 {max} 步，这里声明了 {}", limit.value)).hint("把预算调小，或者把检查拆开"));
            }
        }
        if let (Some(limit), Some(max)) = (contract.bytes, self.max_bytes) {
            if limit.value > max {
                return Err(Diag::new(span(limit.at), format!("{who}最多允许占用 {max} 字节内存，这里声明了 {}", limit.value)).hint("把预算调小：读文件时把 max: 写小一些"));
            }
        }
        Ok(())
    }

    /// 读一份写成文字的政策。一行一条，`#` 后面是注释：
    ///
    /// ```text
    /// name  示例
    /// reads /etc/ /var/log/auth.log
    /// stats /boot/
    /// tightens /etc/cron.d/
    /// demotes /usr/local/bin/
    /// sees  ports procs
    /// steps 1_000_000
    /// bytes 1M
    /// ```
    pub fn parse(text: &str) -> Result<Policy, String> {
        let mut policy = Policy::default();
        for (n, raw) in text.lines().enumerate() {
            let at = |msg: String| format!("政策第 {} 行：{msg}", n + 1);
            let line = raw.split('#').next().unwrap_or("").trim();
            let Some(word) = line.split_whitespace().next() else { continue };
            let rest: Vec<&str> = line.split_whitespace().skip(1).collect();
            if rest.is_empty() {
                return Err(at(format!("`{word}` 后面没有内容")));
            }
            match word {
                "name" => {
                    let name = rest.join(" ");
                    rules::message(&name).map_err(|p| at(format!("名字不行：{}", p.msg)))?;
                    policy.name = name;
                }
                "reads" | "stats" | "tightens" | "demotes" => {
                    for scope in rest {
                        let file = scope.strip_suffix('/').unwrap_or(scope);
                        if file.is_empty() {
                            return Err(at("范围不能是整个根目录".to_string()));
                        }
                        rules::path(file).map_err(|p| at(p.msg))?;
                        let list = match word {
                            "reads" => &mut policy.reads,
                            "stats" => &mut policy.stats,
                            "tightens" => &mut policy.tightens,
                            _ => &mut policy.demotes,
                        };
                        if !list.iter().any(|s| s == scope) {
                            list.push(scope.to_string());
                        }
                    }
                }
                "sees" => {
                    for fact in rest {
                        match fact {
                            "ports" => policy.ports = true,
                            "procs" => policy.procs = true,
                            other => return Err(at(format!("sees 后面不认识 `{other}`，只有 ports 和 procs"))),
                        }
                    }
                }
                "steps" | "bytes" => {
                    let [number] = rest.as_slice() else { return Err(at(format!("`{word}` 后面只写一个数字"))) };
                    let value = number_of(number).ok_or_else(|| at(format!("`{number}` 不是一个数字（可以写 1_000_000、256K、1M）")))?;
                    let slot = if word == "steps" { &mut policy.max_steps } else { &mut policy.max_bytes };
                    if slot.replace(value).is_some() {
                        return Err(at(format!("`{word}` 写了两次")));
                    }
                }
                other => return Err(at(format!("不认识 `{other}`。能写的只有 name、reads、stats、tightens、demotes、sees、steps、bytes"))),
            }
        }
        Ok(policy)
    }
}

/// `1_000_000`、`256K`、`1M`、`2G`。
fn number_of(text: &str) -> Option<u64> {
    let (digits, unit) = match text.as_bytes().last()? {
        b'K' => (&text[..text.len() - 1], 1u64 << 10),
        b'M' => (&text[..text.len() - 1], 1 << 20),
        b'G' => (&text[..text.len() - 1], 1 << 30),
        _ => (text, 1),
    };
    if digits.is_empty() || digits.starts_with('_') || !digits.bytes().all(|b| b.is_ascii_digit() || b == b'_') {
        return None;
    }
    digits.replace('_', "").parse::<u64>().ok()?.checked_mul(unit)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_policy_file_reads_back() {
        let p = Policy::parse("# 注释\nname  示例\n\nreads /etc/ /var/log/auth.log   # 行尾注释\nreads /opt/\nstats /boot/\ntightens /etc/cron.d/ /etc/crontab\ndemotes /usr/local/bin/\nsees  ports procs\nsteps 1_000_000\nbytes 1M\n").unwrap();
        assert_eq!(p, Policy { name: "示例".into(), reads: vec!["/etc/".into(), "/var/log/auth.log".into(), "/opt/".into()], stats: vec!["/boot/".into()], tightens: vec!["/etc/cron.d/".into(), "/etc/crontab".into()], demotes: vec!["/usr/local/bin/".into()], ports: true, procs: true, max_steps: Some(1_000_000), max_bytes: Some(1 << 20) });
        // 什么都没写：什么都不允许。
        assert_eq!(Policy::parse("").unwrap(), Policy::default());
        for (bad, why) in [
            ("reads", "后面没有内容"),
            ("reads /", "整个根目录"),
            ("reads etc/", "从 / 开始"),
            ("reads /etc/../", "`..`"),
            ("reads /etc/*", "`*`"),
            ("sees files", "不认识 `files`"),
            ("steps many", "不是一个数字"),
            ("steps 1 2", "只写一个数字"),
            ("steps 1\nsteps 2", "第 2 行：`steps` 写了两次"),
            ("bytes 99999999999G", "不是一个数字"),
            ("writes /etc/", "不认识 `writes`"),
            ("name a\u{202e}b", "名字不行"),
        ] {
            let e = Policy::parse(bad).expect_err(bad);
            assert!(e.contains(why), "{bad:?}: {e}");
        }
        assert_eq!([number_of("0"), number_of("20_000"), number_of("256K"), number_of("2G"), number_of("K"), number_of("_1"), number_of("1k"), number_of("-1"), number_of("")], [Some(0), Some(20_000), Some(262_144), Some(2 << 30), None, None, None, None, None]);
    }

    #[test]
    fn a_directory_covers_what_is_under_it_and_nothing_else() {
        let scopes = vec!["/etc/".to_string(), "/var/log/auth.log".to_string()];
        for inside in ["/etc/passwd", "/etc/ssh/sshd_config", "/var/log/auth.log"] {
            assert!(covers(&scopes, inside), "{inside}");
        }
        // `/etc/` 不包括名字只是以 etc 开头的别的目录；单个文件不包括它旁边的文件。
        for outside in ["/etcetera/passwd", "/etc", "/var/log/auth.log.1", "/var/log/auth", "/proc/1/environ", "/root/etc/passwd"] {
            assert!(!covers(&scopes, outside), "{outside}");
        }
    }
}
