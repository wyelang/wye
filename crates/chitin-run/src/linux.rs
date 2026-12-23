//! 真的系统（Linux）。只读，只用标准库。
//!
//! 契约里写的是哪个路径，读到的就必须是哪个文件。所以分两步：
//!
//! 1. 先用 `O_PATH | O_NOFOLLOW` 拿到一个“指着这个位置”的句柄。这一步不读内容、不触发设备，最后一段是符号链接也不跟；
//! 2. 问内核这个句柄实际指着哪里（`/proc/self/fd/N`）。中间哪一段是符号链接的话，答案和契约里的路径不一样，拒；
//!    是普通文件，才从**同一个句柄**重新打开来读——中途有人把路径换成别的，读到的还是核对过的那一个。
//!
//! `/proc`、`/sys` 下面的文件也是“普通文件”。能不能看它们是契约和政策的事，不是这里的事。

use std::ffi::{c_char, c_int, CString, OsStr};
use std::fs::{File, Metadata};
use std::io::{ErrorKind, Read};
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::MetadataExt;

use crate::system::{Entry, FsFail, Listener, Proc, System};

/// 内核的常数，不为它们引入一个依赖。`O_NOFOLLOW` 在各种处理器上不一样，只认这两种。
const O_PATH: c_int = 0o10000000;
const O_CLOEXEC: c_int = 0o2000000;
#[cfg(target_arch = "x86_64")]
const O_NOFOLLOW: c_int = 0o400000;
#[cfg(target_arch = "aarch64")]
const O_NOFOLLOW: c_int = 0o100000;
#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
compile_error!("还没有核对过这种处理器上 O_NOFOLLOW 的值");

/// 这个位置上的东西。
struct Spot {
    handle: File,
    meta: Metadata,
}

enum Miss {
    Fs(FsFail),
    /// 路径中间有符号链接。
    Elsewhere,
}

fn fail(e: &std::io::Error) -> FsFail {
    const ENOTDIR: i32 = 20;
    match e.kind() {
        ErrorKind::NotFound => FsFail::NotFound,
        _ if e.raw_os_error() == Some(ENOTDIR) => FsFail::NotFound,
        ErrorKind::PermissionDenied => FsFail::Denied,
        _ => FsFail::Other,
    }
}

fn via(handle: &File) -> String {
    format!("/proc/self/fd/{}", handle.as_raw_fd())
}

/// 指着这个位置的句柄，不打开它本身。
///
/// 这是全部代码里唯一一处 `unsafe`。不能用标准库的 `OpenOptions::custom_flags`：它会先把 `O_ACCMODE` 里的位去掉，
/// 而 musl 把 `O_PATH` 也算在 `O_ACCMODE` 里——静态编译出来的程序里这个标志会被悄悄丢掉，
/// 变成真的去打开：碰上命名管道会一直等着，碰上设备会真的触发它。
#[allow(unsafe_code)]
fn point_at(path: &OsStr) -> std::io::Result<File> {
    extern "C" {
        fn open(path: *const c_char, flags: c_int, ...) -> c_int;
    }
    let path = CString::new(path.as_bytes())?;
    // SAFETY: `path` 是以 0 结尾的字符串，调用期间一直有效；没有 `O_CREAT`，不需要第三个参数。
    let fd = unsafe { open(path.as_ptr(), O_PATH | O_NOFOLLOW | O_CLOEXEC) };
    if fd < 0 {
        return Err(std::io::Error::last_os_error());
    }
    // SAFETY: `fd` 是刚刚打开的，除了这里没有别人拿着它。
    Ok(File::from(unsafe { OwnedFd::from_raw_fd(fd) }))
}

fn look(path: &str) -> Result<Spot, Miss> {
    let io = |e: std::io::Error| Miss::Fs(fail(&e));
    let handle = point_at(path.as_ref()).map_err(io)?;
    let real = std::fs::read_link(via(&handle)).map_err(io)?;
    if real.as_os_str().as_bytes() != path.as_bytes() {
        return Err(Miss::Elsewhere);
    }
    let meta = handle.metadata().map_err(io)?;
    Ok(Spot { handle, meta })
}

/// 只要普通文件。
fn regular(path: &str) -> Result<Spot, FsFail> {
    match look(path) {
        Ok(spot) if spot.meta.is_file() => Ok(spot),
        Ok(_) | Err(Miss::Elsewhere) => Err(FsFail::NotFile),
        Err(Miss::Fs(e)) => Err(e),
    }
}

/// 从核对过的句柄读内容。多读一个字节，就知道是不是超了。不看文件自己报的大小：它可能正在变长，/proc 下面的还都报 0。
fn content(spot: &Spot, max: u64) -> Result<Vec<u8>, FsFail> {
    let file = File::open(via(&spot.handle)).map_err(|e| fail(&e))?;
    let mut out = Vec::new();
    file.take(max.saturating_add(1)).read_to_end(&mut out).map_err(|e| fail(&e))?;
    if out.len() as u64 > max {
        return Err(FsFail::TooBig);
    }
    Ok(out)
}

/// 节点上的文件系统。两张表由节点采集好了给进来：解释器不自己扫端口、不自己翻 `/proc`。
#[derive(Clone, Debug)]
pub struct Linux {
    pub listeners: Result<Vec<Listener>, String>,
    pub procs: Result<Vec<Proc>, String>,
}

impl System for Linux {
    fn read(&self, path: &str, max: u64) -> Result<Vec<u8>, FsFail> {
        content(&regular(path)?, max)
    }

    fn read_dir(&self, path: &str, max: u64, most: usize) -> Result<Vec<Entry>, FsFail> {
        // 目录本身和文件一样对待：先指着它，核对它就是契约里写的那个位置，再从同一个句柄列。
        let spot = match look(path.trim_end_matches('/')) {
            Ok(spot) if spot.meta.is_dir() => spot,
            Ok(_) | Err(Miss::Elsewhere) => return Err(FsFail::NotFile),
            Err(Miss::Fs(e)) => return Err(e),
        };
        let mut names = Vec::new();
        for entry in std::fs::read_dir(via(&spot.handle)).map_err(|e| fail(&e))? {
            if names.len() == most {
                return Err(FsFail::TooBig);
            }
            names.push(entry.map_err(|e| fail(&e))?.file_name());
        }
        names.sort();
        let (mut out, mut left) = (Vec::with_capacity(names.len()), max);
        for name in names {
            // 从目录的句柄往下走一段，最后一段是链接也不跟：不会走到别的目录去。
            let at = std::path::Path::new(&via(&spot.handle)).join(&name);
            let file = point_at(at.as_os_str()).and_then(|handle| Ok(Spot { meta: handle.metadata()?, handle }));
            let got = match file {
                Ok(file) if file.meta.is_file() => content(&file, left),
                Ok(_) => Err(FsFail::NotFile),
                Err(e) => Err(fail(&e)),
            };
            match &got {
                Ok(bytes) => left -= bytes.len() as u64,
                // 装不下的不是某一个文件，是这个目录。
                Err(FsFail::TooBig) => return Err(FsFail::TooBig),
                Err(_) => {}
            }
            out.push((name.as_bytes().to_vec(), got));
        }
        Ok(out)
    }

    fn mode(&self, path: &str) -> Result<u32, FsFail> {
        Ok(regular(path)?.meta.mode() & 0o7777)
    }

    fn exists(&self, path: &str) -> Result<bool, String> {
        match look(path) {
            Ok(_) => Ok(true),
            Err(Miss::Fs(FsFail::NotFound)) => Ok(false),
            Err(Miss::Elsewhere) => Err(format!("{path} 中间有一段是符号链接，看到的不是契约里写的那个位置")),
            Err(Miss::Fs(_)) => Err(format!("看不了 {path} 在不在")),
        }
    }

    fn listeners(&self) -> Result<Vec<Listener>, String> {
        self.listeners.clone()
    }

    fn procs(&self) -> Result<Vec<Proc>, String> {
        self.procs.clone()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::{symlink, PermissionsExt};

    fn linux() -> Linux {
        Linux { listeners: Ok(vec![]), procs: Ok(vec![]) }
    }

    #[test]
    fn only_the_file_named_in_the_contract_is_read() {
        let dir = std::fs::canonicalize(std::env::temp_dir()).unwrap().join(format!("chitin-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("real")).unwrap();
        let p = |name: &str| dir.join(name).to_str().unwrap().to_string();
        std::fs::write(p("real/a"), "0123456789").unwrap();
        std::fs::set_permissions(p("real/a"), std::fs::Permissions::from_mode(0o4640)).unwrap();
        symlink(p("real/a"), p("link")).unwrap();
        symlink(p("real"), p("dir")).unwrap();
        symlink(p("nowhere"), p("dangling")).unwrap();
        let s = linux();

        assert_eq!(s.read(&p("real/a"), 10), Ok(b"0123456789".to_vec()));
        assert_eq!(s.read(&p("real/a"), 9), Err(FsFail::TooBig));
        assert_eq!(s.mode(&p("real/a")), Ok(0o4640));
        assert_eq!(s.read(&p("real/b"), 9), Err(FsFail::NotFound));
        assert_eq!(s.read(&p("real/a/b"), 9), Err(FsFail::NotFound));
        // 符号链接：最后一段是、中间一段是，都不跟。
        for path in ["link", "dir/a", "dangling", "real"] {
            assert_eq!(s.read(&p(path), 10), Err(FsFail::NotFile), "{path}");
            assert_eq!(s.mode(&p(path)), Err(FsFail::NotFile), "{path}");
        }
        assert_eq!((s.exists(&p("real/a")), s.exists(&p("real/b")), s.exists(&p("link")), s.exists(&p("dangling"))), (Ok(true), Ok(false), Ok(true), Ok(true)));
        assert!(s.exists(&p("dir/a")).unwrap_err().contains("符号链接"));
        // 命名管道：没有人在另一头写，真的去打开就会一直等下去。
        assert!(std::process::Command::new("mkfifo").arg(p("pipe")).status().unwrap().success());
        assert_eq!((s.read(&p("pipe"), 10), s.mode(&p("pipe")), s.exists(&p("pipe"))), (Err(FsFail::NotFile), Err(FsFail::NotFile), Ok(true)));
        // 句柄真的只是指着：内核说它带着 O_PATH。
        let handle = point_at(p("real/a").as_ref()).unwrap();
        let info = std::fs::read_to_string(format!("/proc/self/fdinfo/{}", handle.as_raw_fd())).unwrap();
        let flags = info.lines().find_map(|l| l.strip_prefix("flags:")).unwrap().trim();
        assert_eq!(c_int::from_str_radix(flags, 8).unwrap() & O_PATH, O_PATH, "{info}");
        // 目录：每一项都在，按名字排好；链接、管道、子目录不读也不丢；目录自己是链接的不收。
        std::fs::create_dir(p("d")).unwrap();
        std::fs::create_dir(p("d/sub")).unwrap();
        std::fs::write(p("d/b"), "22").unwrap();
        std::fs::write(p("d/a"), "1").unwrap();
        std::fs::write(p("d/sub/deep"), "x").unwrap();
        symlink(p("real/a"), p("d/link")).unwrap();
        assert!(std::process::Command::new("mkfifo").arg(p("d/pipe")).status().unwrap().success());
        symlink(p("d"), p("dlink")).unwrap();
        let entry = |name: &str, content: Result<&str, FsFail>| (name.as_bytes().to_vec(), content.map(|c| c.as_bytes().to_vec()));
        let not = Err(FsFail::NotFile);
        assert_eq!(s.read_dir(&p("d/"), 3, 5), Ok(vec![entry("a", Ok("1")), entry("b", Ok("22")), entry("link", not), entry("pipe", not), entry("sub", not)]));
        assert_eq!((s.read_dir(&p("d/"), 2, 5), s.read_dir(&p("d/"), 3, 4)), (Err(FsFail::TooBig), Err(FsFail::TooBig)));
        assert_eq!((s.read_dir(&p("dlink/"), 9, 9), s.read_dir(&p("real/a/"), 9, 9), s.read_dir(&p("none/"), 9, 9)), (Err(FsFail::NotFile), Err(FsFail::NotFile), Err(FsFail::NotFound)));
        assert_eq!((s.read_dir(&p("dlink/sub/"), 9, 9), s.read_dir(&p("d/sub/"), 9, 9)), (Err(FsFail::NotFile), Ok(vec![entry("deep", Ok("x"))])));
        // 设备。
        assert_eq!(s.read("/dev/zero", 10), Err(FsFail::NotFile));
        // 自己报大小是 0 的文件照样读得到。
        assert!(!s.read("/proc/version", 4096).unwrap().is_empty());
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
