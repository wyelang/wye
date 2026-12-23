//! 解释器碰系统的唯一出口：六件事，都是只读的。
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

/// 摆出来的一套环境：几个文件，两张表。不碰真的系统。
#[derive(Clone, Debug, Default)]
pub struct Sandbox {
    /// 路径 → （内容，权限位）。
    pub files: BTreeMap<String, (Vec<u8>, u32)>,
    /// 单独写明的目录，以 `/` 结尾。有文件在里面的目录不用写。
    pub dirs: BTreeSet<String>,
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
            "dir" => return Err(format!("目录要以 / 结尾：{first}")),
            _ => return Err(format!("不认识 {word}：每行以 port、decoy、proc、mode、file、dir、ports 或 procs 开头")),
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

#[cfg(test)]
mod tests {
    use super::*;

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
