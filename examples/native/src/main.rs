//! 把 `wye native` 出来的机器码接进一个 Rust 程序。
//!
//! 用的是样例里读 nginx 配置的那两个探针（`examples/probes/allow_line.wye`、`proxy_pass_line.wye`）。
//! 它们都用了公理——函数体在程序外面——所以这里两个方向都有：这个程序调用探针，探针回过头来调用这个程序给的函数。
//!
//! 怎么编（只能编给 x86-64 的 Linux；在别的系统上开发也行，下面这样不需要 C 的交叉编译器）：
//!
//! ```text
//! wye native examples/probes/allow_line.wye examples/probes/proxy_pass_line.wye --layout -o nginx.o
//! cd examples/native
//! WYE_OBJECT=/完整的路径/nginx.o CARGO_TARGET_X86_64_UNKNOWN_LINUX_MUSL_LINKER=rust-lld \
//!     cargo build --release --target x86_64-unknown-linux-musl
//! printf 'allow 203.0.113.0/24;\nproxy_pass http://blue:8080/;\n' | target/x86_64-unknown-linux-musl/release/wye-native-example
//! ```
//!
//! `--layout` 印出来的就是下面这些数的来历：结果占几个字、每个字里是什么；外面的函数收几个字、交几个字。
//!
//! `unsafe` 全在这个文件里，一共三种：调用探针；探针交回来的地址；外面的函数读写探针给它的那两块内存。
//! 前两种各包成了一个函数，别处用不着再写。探针的机器码没有谁核对过：这几处靠的是它和解释器比出来的
//! “说的一样”，不是证明——所以交回来的地址这里自己再比一遍，不直接拿来用。

use std::io::BufRead;

/// 给探针的一段文字：地址和字节数。
#[repr(C)]
struct Text {
    ptr: *const u8,
    len: u64,
}

extern "C" {
    /// `probe allow_line(line: Str max 4K) -> Option<Int>`：结果两个字。
    fn wye_allow_line(texts: *const Text, out: *mut u64) -> u64;
    /// `probe proxy_pass_line(line: Str max 4K) -> Option<Str>`：结果三个字。
    fn wye_proxy_pass_line(texts: *const Text, out: *mut u64) -> u64;
}

/// 探针没有给出结果。
#[derive(Debug, PartialEq)]
enum Refused {
    /// 给的文字比契约里写的 `max` 长。
    TooLong,
    /// 算术出了范围，或者外面的函数交出来的值不守它的保证。
    Broken,
}

/// 调用一个只收一段文字的探针。`N` 是它的结果占几个字。
fn call<const N: usize>(probe: unsafe extern "C" fn(*const Text, *mut u64) -> u64, line: &str) -> Result<[u64; N], Refused> {
    let text = Text { ptr: line.as_ptr(), len: line.len() as u64 };
    let mut out = [0; N];
    // 安全：`text` 指着一段活着的文字；`out` 有 N 个字——N 写对了没有，是调用的一方照 `--layout` 核对的。
    match unsafe { probe(&text, out.as_mut_ptr()) } {
        0 => Ok(out),
        1 => Err(Refused::TooLong),
        _ => Err(Refused::Broken),
    }
}

/// 探针交出来的一段文字。它说的是一个地址；这里不信，照“它只能是 `line` 里的一截”再比一遍，用安全的办法切出来。
/// （探针交出写在它自己的机器码里的文字时不在 `line` 里：那样的探针要另外处理，这两个不会。）
fn piece(line: &str, at: u64, len: u64) -> Result<&str, Refused> {
    if len == 0 {
        return Ok("");
    }
    let start = (at as usize).checked_sub(line.as_ptr() as usize).ok_or(Refused::Broken)?;
    line.get(start..start.saturating_add(len as usize)).ok_or(Refused::Broken)
}

/// 这一行 `allow 地址;` 放行的网段，主机位有几位。
fn allow_line(line: &str) -> Result<Option<i64>, Refused> {
    let [some, bits] = call(wye_allow_line, line)?;
    Ok((some == 1).then_some(bits as i64))
}

/// 这一行 `proxy_pass 网址;` 把请求转给了哪台主机。
fn proxy_pass_line(line: &str) -> Result<Option<&str>, Refused> {
    let [some, at, len] = call(wye_proxy_pass_line, line)?;
    if some != 1 {
        return Ok(None);
    }
    piece(line, at, len).map(Some)
}

// ── 探针要的那两个外面的函数 ──────────────────────────────

/// 探针给过来的一段文字。它是探针收到的那段文字里的一截；万一不是正经的 UTF-8，当成空的。
///
/// # Safety
/// `at` 起的 `len` 个字节要读得到，而且在 `'a` 这段时间里不变。
unsafe fn given<'a>(at: u64, len: u64) -> &'a str {
    std::str::from_utf8(std::slice::from_raw_parts(at as *const u8, len as usize)).unwrap_or_default()
}

/// `axiom fn host_bits(net: Str max 4K) -> Int`：收两个字（地址、字节数），交一个字。
///
/// # Safety
/// 只给探针的机器码调用：`args` 指着两个字，`out` 指着一个字。
#[no_mangle]
pub unsafe extern "C" fn wye_axiom_host_bits(args: *const u64, out: *mut u64) {
    *out = host_bits(given(*args, *args.add(1))) as u64;
}

/// `axiom fn url_host(url: Str max 4K) -> Option<Str> max 255`：收两个字，交三个字（有没有、地址、字节数）。
/// 交出去的文字是收到的那一段里切出来的——探针回头会查，指到别处去它就当作没有结果。
///
/// # Safety
/// 只给探针的机器码调用：`args` 指着两个字，`out` 指着三个字。
#[no_mangle]
pub unsafe extern "C" fn wye_axiom_url_host(args: *const u64, out: *mut u64) {
    // `out` 进来的时候是零，也就是 `None`。
    if let Some(host) = url_host(given(*args, *args.add(1))) {
        *out = 1;
        *out.add(1) = host.as_ptr() as u64;
        *out.add(2) = host.len() as u64;
    }
}

/// 一个 IPv4 网段的主机位有几位：`203.0.113.0/24` 是 8，单独一个地址是 0，认不出来的是 -1。只看斜杠后面的数，够当例子用。
fn host_bits(net: &str) -> i64 {
    match net.rsplit_once('/') {
        Some((addr, n)) => match n.parse::<i64>() {
            Ok(n) if (0..=32).contains(&n) && !addr.is_empty() => 32 - n,
            _ => -1,
        },
        None if net.is_empty() => -1,
        None => 0,
    }
}

/// 网址里的主机那一段：`http://名字@主机:8080/x` 是“主机”，IPv6 地址连方括号一起。没有、或者比 255 字节长，就没有。
fn url_host(url: &str) -> Option<&str> {
    let rest = url.split_once("://")?.1;
    let authority = rest.split(['/', '?', '#']).next()?;
    let host = authority.rsplit_once('@').map_or(authority, |(_, host)| host);
    let host = if host.starts_with('[') { &host[..=host.find(']')?] } else { host.split(':').next()? };
    (!host.is_empty() && host.len() <= 255).then_some(host)
}

fn main() {
    for line in std::io::stdin().lock().lines() {
        let line = line.expect("读不了标准输入");
        println!("allow_line {:?}　proxy_pass_line {:?}　{line}", allow_line(&line), proxy_pass_line(&line));
    }
}
