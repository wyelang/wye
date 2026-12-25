//! 解释器碰系统的唯一出口：六件事是只读的（[`System`]），两件是动手的（[`Hands`]）。
//!
//! 执行检查的入口拿到的只有 [`System`]，在类型上就没有手；只有执行修复的入口拿 [`Hands`]。
//! 动手的那两件每做一次交出一份 [`Change`]：改的是什么、原来什么样。拿着它可以改回去。
//!
//! 解释器自己不打开文件、不看端口。它要的东西都从 [`System`] 来：节点上用 [`crate::linux::Linux`]，
//! 测试和开发机上用 [`Sandbox`]（内存里的一组文件和两张表）。

use std::collections::{BTreeMap, BTreeSet};

/// 读文件、看属性时出的错。对应程序里的 `FsError`。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FsFail {
    NotFound,
    Denied,
    TooBig,
    /// 目录、设备、管道、符号链接。
    NotFile,
    Other,
}

/// 目录下的一项：名字，和它的内容（或者为什么读不了）。
pub type Entry = (Vec<u8>, Result<Vec<u8>, FsFail>);

/// 监听端口表里的一项。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Listener {
    pub port: u16,
    pub process: String,
    /// 只在本机能连上。
    pub loopback: bool,
    /// 节点自己为了诱捕而开的端口。解释器把它们去掉，程序看不到。
    pub decoy: bool,
}

/// 进程表里的一项。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proc {
    pub pid: u32,
    pub name: String,
}

/// 节点给检查看的东西。`Err(原因)` 是“给不出来”：用到它的检查以“查不了”结束，不会当成“没有”。
pub trait System {
    /// 读一个普通文件，最多 `max` 字节；更长就是 [`FsFail::TooBig`]。路径上任何一段是符号链接都不跟过去。
    fn read(&self, path: &str, max: u64) -> Result<Vec<u8>, FsFail>;
    /// 读一个目录下的每个文件，不进子目录。`path` 以 `/` 结尾。
    ///
    /// 目录里有的都要给出来，按名字的字节顺序排好：子目录、链接、读不了的文件也各占一项，内容是 `Err`。
    /// 多于 `most` 项，或者内容加起来超过 `max` 字节，整个就是 [`FsFail::TooBig`]，不能只给一部分。
    fn read_dir(&self, path: &str, max: u64, most: usize) -> Result<Vec<Entry>, FsFail>;
    /// 权限位（低 12 位）。只对普通文件。
    fn mode(&self, path: &str) -> Result<u32, FsFail>;
    /// 这个路径上有没有东西，不管是什么。看不出来就说看不出来。
    fn exists(&self, path: &str) -> Result<bool, String>;
    fn listeners(&self) -> Result<Vec<Listener>, String>;
    fn procs(&self) -> Result<Vec<Proc>, String>;
}

/// “其他用户可写”那一位。
pub const OTHERS_WRITE: u32 = 0o002;

/// SUID 和 SGID 两位：带着它们的程序，谁执行都是以文件的主人（组）的身份在跑。
pub const SETID: u32 = 0o6000;

/// 修复能做的动作。只有这两种，都是去掉权限位。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Act {
    /// 去掉“其他用户可写”。
    Tighten,
    /// 去掉 SUID、SGID 位。
    Demote,
}

impl Act {
    /// 这种动作去掉的是哪几位。
    pub fn bits(self) -> u32 {
        match self {
            Act::Tighten => OTHERS_WRITE,
            Act::Demote => SETID,
        }
    }

    fn word(self) -> &'static str {
        match self {
            Act::Tighten => "tighten",
            Act::Demote => "demote",
        }
    }
}

/// 一处改动，和改回去要知道的东西。修复留下改动时交出来的凭据就是它。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Change {
    pub act: Act,
    pub path: String,
    /// 改之前、改之后的权限位（低 12 位）。
    pub before: u32,
    pub after: u32,
    /// 改的是哪个文件（设备号、节点号）。改回去的时候，路径上的得还是它。
    pub dev: u64,
    pub ino: u64,
    /// 去掉特权位的那一刻之后，文件“状态改变时间”（ctime）是多少：秒、纳秒。别的动作没有。
    ///
    /// 撤回这种改动是把特权位**加回去**。加之前要知道文件还是当时那个样子：内容、主人、权限位
    /// 只要被动过，内核就会改这个时间，而它不能由程序随意设定。对不上，就不加。
    pub stamp: Option<(i64, u32)>,
}

impl Change {
    /// 写成一行字，给人留着。
    pub fn token(&self) -> String {
        let stamp = self.stamp.map_or(String::new(), |(secs, nanos)| format!("{secs}.{nanos:09}|"));
        format!("{}|{:o}|{:o}|{}|{}|{stamp}{}", self.act.word(), self.before, self.after, self.dev, self.ino, self.path)
    }

    /// 从一行字读回来。只认两种改动：去掉了“其他用户可写”，或者去掉了 SUID、SGID 位；别的位没有动；
    /// 路径是契约里那种写法。所以一份凭据最多能做的，是给一个普通文件把去掉的那几位加回去。
    pub fn parse(token: &str) -> Option<Change> {
        let (word, rest) = token.split_once('|')?;
        let act = [Act::Tighten, Act::Demote].into_iter().find(|a| a.word() == word)?;
        let mut parts = rest.splitn(if act == Act::Demote { 6 } else { 5 }, '|');
        let before = u32::from_str_radix(parts.next()?, 8).ok()?;
        let after = u32::from_str_radix(parts.next()?, 8).ok()?;
        let (dev, ino) = (parts.next()?.parse().ok()?, parts.next()?.parse().ok()?);
        let stamp = match act {
            Act::Tighten => None,
            Act::Demote => {
                let (secs, nanos) = parts.next()?.split_once('.')?;
                Some((secs.parse().ok()?, nanos.parse().ok().filter(|n| *n < 1_000_000_000)?))
            }
        };
        let change = Change { act, path: parts.next()?.to_string(), before, after, dev, ino, stamp };
        let sound = before <= 0o7777 && before & act.bits() != 0 && after == before & !act.bits() && wye_core::rules::path(&change.path).is_ok();
        // 只有一种写法：读回来再写出去，得和给的一字不差。
        (sound && change.token() == token).then_some(change)
    }
}

/// 能动手的系统。执行修复时用它；它能看的和 [`System`] 一样。
pub trait Hands: System {
    /// 只看的那一面。
    fn look(&self) -> &dyn System;
    /// 去掉一个普通文件的“其他用户可写”。本来就没有这一位：`Ok(None)`，什么都没动。
    /// 路径上任何一段是符号链接都不跟过去；不是普通文件就是 [`FsFail::NotFile`]。
    fn tighten(&mut self, path: &str) -> Result<Option<Change>, FsFail>;
    /// 去掉一个普通文件的 SUID、SGID 位，别的位不动。本来就没有这两位：`Ok(None)`，什么都没动。
    /// 路径和文件的规矩同 [`Hands::tighten`]。交出来的 [`Change`] 里记着改完那一刻文件的 ctime。
    fn demote(&mut self, path: &str) -> Result<Option<Change>, FsFail>;
    /// 把一处改动改回去。路径上的得还是那个文件，权限位得还是改完之后的样子；不是的话不动它，说明为什么。
    /// 已经是改之前的样子了，算改回去了。
    ///
    /// 改回去的是特权位的话再多一道：文件的 ctime 得还是改完那一刻的（之后没有人动过它），加回去以后再看一眼真的加上了。
    fn restore(&mut self, change: &Change) -> Result<(), String>;
}

/// 摆出来的一套环境：几个文件，两张表。不碰真的系统。
#[derive(Clone, Debug, Default)]
pub struct Sandbox {
    /// 路径 → （内容，权限位）。
    pub files: BTreeMap<String, (Vec<u8>, u32)>,
    /// 单独写明的目录，以 `/` 结尾。有文件在里面的目录不用写。
    pub dirs: BTreeSet<String>,
    /// 不让改权限位的文件：对它动手是 [`FsFail::Denied`]，改回去也不行。
    pub frozen: BTreeSet<String>,
    /// 每个文件被动过几次，当它的 ctime 用。这里的动作每改一次加一；测试里要装作“有人动过”，自己加。
    pub touched: BTreeMap<String, i64>,
    pub listeners: Option<Vec<Listener>>,
    pub procs: Option<Vec<Proc>>,
}

impl Sandbox {
    /// 从一段文字读：每行一项，`#` 开头的是注释。
    ///
    /// ```text
    /// port 22 any sshd            端口、any 或 loopback、进程名
    /// decoy 2323 any trap         诱捕端口
    /// proc 1234 nginx             进程号、进程名
    /// mode /etc/shadow 0640       给一个文件改权限位（文件没有就建一个空的）
    /// file /etc/motd hello\n      一个小文件；内容里 \n \t \\ 是转义
    /// dir /etc/cron.d/            一个目录（里面有文件的不用写）
    /// frozen /etc/motd            这个文件的权限位不让改
    /// ```
    ///
    /// 写了 `port`、`decoy` 或 `proc` 就有对应的表；要一张空表，写 `ports` 或 `procs`。
    pub fn parse(text: &str) -> Result<Sandbox, String> {
        let mut out = Sandbox::default();
        for (i, line) in text.lines().enumerate() {
            let line = line.trim();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            out.line(line).map_err(|e| format!("第 {} 行：{e}", i + 1))?;
        }
        Ok(out)
    }

    fn line(&mut self, line: &str) -> Result<(), String> {
        let (word, rest) = line.split_once(' ').unwrap_or((line, ""));
        let (first, rest) = rest.trim().split_once(' ').unwrap_or((rest.trim(), ""));
        let rest = rest.trim();
        match word {
            "ports" => _ = self.listeners.get_or_insert_with(Vec::new),
            "procs" => _ = self.procs.get_or_insert_with(Vec::new),
            "port" | "decoy" => {
                let port = first.parse().map_err(|_| format!("端口号不对：{first}"))?;
                let (side, process) = rest.split_once(' ').unwrap_or((rest, ""));
                let loopback = match side {
                    "any" => false,
                    "loopback" => true,
                    _ => return Err("端口号后面写 any 或 loopback".into()),
                };
                self.listeners.get_or_insert_with(Vec::new).push(Listener { port, process: process.trim().into(), loopback, decoy: word == "decoy" });
            }
            "proc" => {
                let pid = first.parse().map_err(|_| format!("进程号不对：{first}"))?;
                self.procs.get_or_insert_with(Vec::new).push(Proc { pid, name: rest.into() });
            }
            "mode" => {
                let mode = u32::from_str_radix(rest, 8).map_err(|_| format!("权限位要写成八进制：{rest}"))?;
                self.files.entry(first.into()).or_default().1 = mode;
            }
            "file" => {
                let content = rest.replace("\\\\", "\0").replace("\\n", "\n").replace("\\t", "\t").replace('\0', "\\");
                self.files.insert(first.into(), (content.into(), 0o644));
            }
            "dir" if first.ends_with('/') => _ = self.dirs.insert(first.into()),
            "frozen" if !first.is_empty() => _ = self.frozen.insert(first.into()),
            "dir" => return Err(format!("目录要以 / 结尾：{first}")),
            _ => return Err(format!("不认识 {word}：每行以 port、decoy、proc、mode、file、dir、frozen、ports 或 procs 开头")),
        }
        Ok(())
    }
}

impl System for Sandbox {
    fn read(&self, path: &str, max: u64) -> Result<Vec<u8>, FsFail> {
        match self.files.get(path) {
            None => Err(FsFail::NotFound),
            Some((content, _)) if content.len() as u64 > max => Err(FsFail::TooBig),
            Some((content, _)) => Ok(content.clone()),
        }
    }

    fn read_dir(&self, path: &str, max: u64, most: usize) -> Result<Vec<Entry>, FsFail> {
        let mut out: BTreeMap<Vec<u8>, Result<Vec<u8>, FsFail>> = BTreeMap::new();
        let all = self.files.iter().map(|(p, (content, _))| (p, Some(content))).chain(self.dirs.iter().map(|p| (p, None)));
        let mut found = self.dirs.contains(path);
        for (p, content) in all {
            let Some(rest) = p.strip_prefix(path).filter(|r| !r.is_empty()) else { continue };
            found = true;
            match (rest.split_once('/'), content) {
                (None, Some(content)) => _ = out.insert(rest.into(), Ok(content.clone())),
                // 子目录只占一项，不看里面。
                (Some((sub, _)), _) => _ = out.insert(sub.into(), Err(FsFail::NotFile)),
                (None, None) => {}
            }
        }
        if !found {
            return Err(if self.files.contains_key(path.trim_end_matches('/')) { FsFail::NotFile } else { FsFail::NotFound });
        }
        let bytes: u64 = out.values().flatten().map(|c| c.len() as u64).sum();
        if out.len() > most || bytes > max {
            return Err(FsFail::TooBig);
        }
        Ok(out.into_iter().collect())
    }

    fn mode(&self, path: &str) -> Result<u32, FsFail> {
        self.files.get(path).map(|(_, mode)| *mode).ok_or(FsFail::NotFound)
    }

    fn exists(&self, path: &str) -> Result<bool, String> {
        Ok(self.files.contains_key(path))
    }

    fn listeners(&self) -> Result<Vec<Listener>, String> {
        self.listeners.clone().ok_or_else(|| "没有给出监听端口表".into())
    }

    fn procs(&self) -> Result<Vec<Proc>, String> {
        self.procs.clone().ok_or_else(|| "没有给出进程表".into())
    }
}

impl Hands for Sandbox {
    fn look(&self) -> &dyn System {
        self
    }

    fn tighten(&mut self, path: &str) -> Result<Option<Change>, FsFail> {
        self.drop_bits(path, Act::Tighten)
    }

    fn demote(&mut self, path: &str) -> Result<Option<Change>, FsFail> {
        self.drop_bits(path, Act::Demote)
    }

    fn restore(&mut self, change: &Change) -> Result<(), String> {
        let frozen = self.frozen.contains(&change.path);
        let touched = self.touched.get(&change.path).copied().unwrap_or(0);
        let Some((_, mode)) = self.files.get_mut(&change.path) else { return Err(format!("{} 不在了", change.path)) };
        match *mode & 0o7777 {
            now if now == change.before => Ok(()),
            now if now != change.after => Err(format!("{} 的权限位在修复之后又被改过（现在是 {now:o}），没有动它", change.path)),
            _ if frozen => Err(format!("{} 的权限位不让改", change.path)),
            _ if change.act == Act::Demote && change.stamp != Some((touched, 0)) => Err(format!("{} 在修复之后被动过，不替它把 SUID、SGID 位加回去", change.path)),
            _ => {
                *mode = change.before;
                *self.touched.entry(change.path.clone()).or_default() += 1;
                Ok(())
            }
        }
    }
}

impl Sandbox {
    fn drop_bits(&mut self, path: &str, act: Act) -> Result<Option<Change>, FsFail> {
        let frozen = self.frozen.contains(path);
        let Some((_, mode)) = self.files.get_mut(path) else {
            return Err(if self.dirs.contains(&format!("{path}/")) { FsFail::NotFile } else { FsFail::NotFound });
        };
        let before = *mode & 0o7777;
        if before & act.bits() == 0 {
            return Ok(None);
        }
        if frozen {
            return Err(FsFail::Denied);
        }
        *mode = before & !act.bits();
        let after = *mode;
        let touched = self.touched.entry(path.to_string()).or_default();
        *touched += 1;
        let stamp = (act == Act::Demote).then_some((*touched, 0));
        Ok(Some(Change { act, path: path.to_string(), before, after, dev: 0, ino: 0, stamp }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_change_is_one_line_and_reads_back_only_if_it_is_a_tightening() {
        let c = Change { act: Act::Tighten, path: "/opt/app/conf".into(), before: 0o666, after: 0o664, dev: 2049, ino: 77, stamp: None };
        assert_eq!(c.token(), "tighten|666|664|2049|77|/opt/app/conf");
        assert_eq!(Change::parse(&c.token()), Some(c));
        for bad in [
            "tighten|664|664|1|2|/a",    // 本来就没有那一位
            "tighten|666|660|1|2|/a",    // 动了别的位
            "tighten|666|667|1|2|/a",
            "tighten|664|666|1|2|/a",    // 反过来的：放宽
            "tighten|17777|17775|1|2|/a", // 不止 12 位
            "tighten|0666|0664|1|2|/a",  // 另一种写法
            "tighten|+666|664|1|2|/a",
            "tighten|666|664|1|2|a",     // 路径不是写全了的
            "tighten|666|664|1|2|/a/../b",
            "tighten|666|664|1|2|/a/",
            "tighten|666|664|x|2|/a",
            "tighten|666|664|1|2",
            "chmod|666|/a",
            "tighten|666|664|1|2|5.000000007|/a", // 这种动作不带时间：多出来的那一段成了路径的一部分，不是写全了的路径
            "",
        ] {
            assert_eq!(Change::parse(bad), None, "{bad}");
        }
    }

    #[test]
    fn a_demotion_reads_back_only_if_it_took_away_the_special_bits_and_nothing_else() {
        let c = Change { act: Act::Demote, path: "/usr/local/bin/tool".into(), before: 0o4755, after: 0o755, dev: 2049, ino: 78, stamp: Some((1_798_000_000, 7)) };
        assert_eq!(c.token(), "demote|4755|755|2049|78|1798000000.000000007|/usr/local/bin/tool");
        assert_eq!(Change::parse(&c.token()), Some(c));
        // 两位都有、只有 SGID：去掉的就是有的那几位。
        for good in ["demote|6755|755|1|2|5.000000000|/a", "demote|2711|711|1|2|-5.999999999|/a", "demote|7777|1777|1|2|0.000000000|/a.b"] {
            assert_eq!(Change::parse(good).map(|c| c.token()).as_deref(), Some(good));
        }
        for bad in [
            "demote|755|755|1|2|5.000000000|/a",      // 本来就没有特权位
            "demote|4755|4755|1|2|5.000000000|/a",    // 没有去掉
            "demote|6755|4755|1|2|5.000000000|/a",    // 只去掉一半
            "demote|4755|744|1|2|5.000000000|/a",     // 动了别的位
            "demote|755|4755|1|2|5.000000000|/a",     // 反过来的：加上特权位
            "demote|14755|10755|1|2|5.000000000|/a",  // 不止 12 位
            "demote|4755|755|1|2|/a",                  // 没有时间
            "demote|4755|755|1|2|5|/a",
            "demote|4755|755|1|2|5.7|/a",              // 纳秒不是写满九位的
            "demote|4755|755|1|2|5.1000000000|/a",
            "demote|4755|755|1|2|5.-00000007|/a",
            "demote|4755|755|1|2|+5.000000007|/a",
            "demote|4755|755|1|2|5.000000007|a",
            "demote|4755|755|1|2|5.000000007|/a/../b",
            "tighten|4755|755|1|2|/a",                 // 动作和去掉的位对不上
            "demote|666|664|1|2|5.000000007|/a",
        ] {
            assert_eq!(Change::parse(bad), None, "{bad}");
        }
    }

    #[test]
    fn a_sandbox_takes_special_bits_away_and_only_gives_them_back_to_an_untouched_file() {
        let mut s = Sandbox::parse("mode /a 4755\nmode /b 0755\nmode /c 6711\nmode /d 2755\nfrozen /d\ndir /e/\n").unwrap();
        let a = s.demote("/a").unwrap().unwrap();
        assert_eq!((a.act, a.before, a.after, s.mode("/a")), (Act::Demote, 0o4755, 0o755, Ok(0o755)));
        let c = s.demote("/c").unwrap().unwrap();
        assert_eq!((c.before, c.after, s.mode("/c")), (0o6711, 0o711, Ok(0o711)));
        // 本来就没有：不动，没有凭据。不让改的、目录、不在的：各是各的错。
        assert_eq!((s.demote("/a"), s.demote("/b")), (Ok(None), Ok(None)));
        assert_eq!((s.demote("/d"), s.demote("/e"), s.demote("/none")), (Err(FsFail::Denied), Err(FsFail::NotFile), Err(FsFail::NotFound)));
        // 没有人动过：加回去。再来一次也不出错。
        assert_eq!((s.restore(&a), s.mode("/a")), (Ok(()), Ok(0o4755)));
        assert_eq!(s.restore(&a), Ok(()));
        // 有人动过（权限位还是改完的样子，比如内容被换了）：不加回去。
        *s.touched.get_mut("/c").unwrap() += 1;
        assert!(s.restore(&c).unwrap_err().contains("被动过"));
        assert_eq!(s.mode("/c"), Ok(0o711));
        // 去掉“其他用户可写”的不看这个：加回去的不是特权位。
        let mut s = Sandbox::parse("mode /w 0666\n").unwrap();
        let w = s.tighten("/w").unwrap().unwrap();
        assert_eq!((w.act, w.stamp), (Act::Tighten, None));
        *s.touched.get_mut("/w").unwrap() += 1;
        assert_eq!((s.restore(&w), s.mode("/w")), (Ok(()), Ok(0o666)));
    }

    #[test]
    fn a_sandbox_has_hands_too() {
        let mut s = Sandbox::parse("mode /a 0666\nmode /b 0644\nmode /c 0777\nfrozen /c\ndir /d/\n").unwrap();
        let change = s.tighten("/a").unwrap().unwrap();
        assert_eq!((change.before, change.after, s.mode("/a")), (0o666, 0o664, Ok(0o664)));
        // 已经没有那一位了：什么都不动，也没有凭据。
        assert_eq!((s.tighten("/a"), s.tighten("/b")), (Ok(None), Ok(None)));
        assert_eq!((s.tighten("/c"), s.tighten("/d"), s.tighten("/none")), (Err(FsFail::Denied), Err(FsFail::NotFile), Err(FsFail::NotFound)));
        assert_eq!((s.restore(&change), s.mode("/a")), (Ok(()), Ok(0o666)));
        // 改回去过了，再来一次也不出错。
        assert_eq!(s.restore(&change), Ok(()));
        // 修复之后有人又改过：不动它。
        s.files.get_mut("/a").unwrap().1 = 0o600;
        assert!(s.restore(&change).unwrap_err().contains("又被改过"));
        assert_eq!(s.mode("/a"), Ok(0o600));
        s.files.remove("/a");
        assert!(s.restore(&change).unwrap_err().contains("不在了"));
    }

    #[test]
    fn a_sandbox_is_read_line_by_line() {
        let s = Sandbox::parse("# 注释\n\nport 22 any sshd\ndecoy 2323 loopback a b\nproc 7 my proc\nmode /etc/shadow 0640\nfile /etc/motd a\\n\\\\n b\\t\n").unwrap();
        assert_eq!(s.listeners.as_ref().unwrap()[0], Listener { port: 22, process: "sshd".into(), loopback: false, decoy: false });
        assert_eq!(s.listeners.as_ref().unwrap()[1], Listener { port: 2323, process: "a b".into(), loopback: true, decoy: true });
        assert_eq!(s.procs(), Ok(vec![Proc { pid: 7, name: "my proc".into() }]));
        assert_eq!((s.mode("/etc/shadow"), s.mode("/x")), (Ok(0o640), Err(FsFail::NotFound)));
        assert_eq!(s.read("/etc/motd", 100), Ok(b"a\n\\n b\t".to_vec()));
        assert_eq!(s.read("/etc/motd", 3), Err(FsFail::TooBig));
        // 没有写的表是“给不出来”，不是空的。
        assert!(Sandbox::parse("file /a").unwrap().listeners().is_err());
        assert_eq!(Sandbox::parse("ports").unwrap().listeners(), Ok(vec![]));
        let s = Sandbox::parse("file /d/b 2\nfile /d/a 1\nfile /d/sub/x 3\nfile /dd 4\ndir /empty/\n").unwrap();
        let entry = |name: &str, content: Result<&str, FsFail>| (name.as_bytes().to_vec(), content.map(|c| c.as_bytes().to_vec()));
        assert_eq!(s.read_dir("/d/", 2, 3), Ok(vec![entry("a", Ok("1")), entry("b", Ok("2")), entry("sub", Err(FsFail::NotFile))]));
        assert_eq!((s.read_dir("/d/", 1, 3), s.read_dir("/d/", 2, 2)), (Err(FsFail::TooBig), Err(FsFail::TooBig)));
        assert_eq!((s.read_dir("/empty/", 1, 1), s.read_dir("/none/", 1, 1), s.read_dir("/dd/", 1, 1)), (Ok(vec![]), Err(FsFail::NotFound), Err(FsFail::NotFile)));
        for bad in ["dir /etc", "port x any a", "port 22 a", "mode /a 9", "what", "port 70000 any x"] {
            assert!(Sandbox::parse(bad).unwrap_err().contains("第 1 行"), "{bad}");
        }
    }
}
