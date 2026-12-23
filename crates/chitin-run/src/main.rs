//! `chitin`：节点上的命令行。核对一个程序包，或者核对完再执行。里面没有前端的任何代码。

use std::process::ExitCode;
use std::time::Instant;

use chitin::Admitted;
use chitin_run::{Finding, Ran, Sandbox, System};

const USAGE: &str = "\
几丁（Chitin）：Wye 程序包的检查器和解释器

用法：
  chitin check <程序包>...                 重新核对类型、权限、终止、预算
  chitin run [--facts <文件>] <程序包>     核对，然后在这台机器上执行（只在 Linux 上）
  chitin run --sandbox <文件> <程序包>     核对，然后在一套摆出来的环境里执行，不碰这台机器
  chitin --version

  加 --json：结果印成一行 JSON

  --facts 的文件给出监听端口表和进程表（检查自己不去扫）；--sandbox 的文件还给出文件。每行一项：
    port 22 any sshd    decoy 2323 any trap    proc 1234 nginx
    mode /etc/shadow 0640    file /etc/motd hello\\n

退出码：0 没有发现问题（check：全部放行）；1 命中；3 查不了；4 几丁不放行；2 用法不对或者读不了文件";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let result = match args.first().map(String::as_str) {
        Some("check") => check(&args[1..]),
        Some("run") => run(&args[1..]),
        Some("--version" | "-V") => {
            println!("chitin {}（核心表示版本 {}）", env!("CARGO_PKG_VERSION"), wye_core::ir::VERSION);
            Ok(0)
        }
        Some("--help" | "-h" | "help") => {
            println!("{USAGE}");
            Ok(0)
        }
        _ => Err(USAGE.to_string()),
    };
    ExitCode::from(result.unwrap_or_else(|e| {
        eprintln!("{e}");
        2
    }))
}

struct Options {
    json: bool,
    facts: Option<String>,
    sandbox: Option<String>,
    files: Vec<String>,
}

fn options(args: &[String], with_system: bool) -> Result<Options, String> {
    let mut out = Options { json: false, facts: None, sandbox: None, files: Vec::new() };
    let mut rest = args.iter();
    while let Some(a) = rest.next() {
        match a.as_str() {
            "--json" => out.json = true,
            "--facts" | "--sandbox" if with_system => {
                let path = rest.next().ok_or(format!("{a} 后面要给一个文件"))?;
                *if a == "--facts" { &mut out.facts } else { &mut out.sandbox } = Some(path.clone());
            }
            flag if flag.starts_with("--") => return Err(format!("不认识的选项 {flag}\n\n{USAGE}")),
            path => out.files.push(path.to_string()),
        }
    }
    if out.files.is_empty() {
        return Err(format!("没有给出程序包\n\n{USAGE}"));
    }
    Ok(out)
}

fn read(path: &str) -> Result<Vec<u8>, String> {
    std::fs::read(path).map_err(|e| format!("读不了 {path}：{e}"))
}

fn check(args: &[String]) -> Result<u8, String> {
    let options = options(args, false)?;
    let mut code = 0;
    for path in &options.files {
        match chitin::admit(&read(path)?) {
            Ok(a) if options.json => println!("{{\"file\":{},\"admitted\":true,\"check\":{},\"steps\":{},\"bytes\":{}}}", quote(path), quote(&a.program().name), a.steps(), a.bytes()),
            Ok(a) => println!("放行  {path}\n  {}", describe(&a)),
            Err(e) => {
                code = 4;
                if options.json {
                    println!("{{\"file\":{},\"admitted\":false,\"reason\":{}}}", quote(path), quote(&e.to_string()));
                } else {
                    eprintln!("{path}：{e}");
                }
            }
        }
    }
    Ok(code)
}

/// 照着契约念一遍。几丁核对过：程序用到的就是这些。
fn describe(a: &Admitted) -> String {
    let c = &a.program().contract;
    let paths = |label: &str, list: &[wye_core::ir::Grant]| (!list.is_empty()).then(|| format!("{label} {}", list.iter().map(|g| g.path.as_str()).collect::<Vec<_>>().join("、")));
    let mut parts: Vec<String> = [paths("读", &c.reads), paths("看属性", &c.stats)].into_iter().flatten().collect();
    parts.extend(c.ports.map(|_| "看监听端口表".to_string()));
    parts.extend(c.procs.map(|_| "看进程表".to_string()));
    if parts.is_empty() {
        parts.push("不碰系统".to_string());
    }
    parts.push(format!("最坏 {} 步（预算 {}）", a.steps(), c.steps.map_or(0, |l| l.value)));
    parts.push(format!("最多读进 {} 字节", a.bytes()));
    format!("{}：{}", a.program().name, parts.join("；"))
}

fn run(args: &[String]) -> Result<u8, String> {
    let options = options(args, true)?;
    let [path] = options.files.as_slice() else { return Err("一次只跑一个程序包".into()) };
    let sandbox = |path: &str| {
        let text = String::from_utf8(read(path)?).map_err(|_| format!("{path} 不是 UTF-8 编码的文本"))?;
        Sandbox::parse(&text).map_err(|e| format!("{path}：{e}"))
    };
    let system: Box<dyn System + Sync> = match (&options.sandbox, &options.facts) {
        (Some(_), Some(_)) => return Err("--facts 和 --sandbox 只能给一个".into()),
        (Some(path), None) => Box::new(sandbox(path)?),
        (None, facts) => here(facts.as_deref().map(sandbox).transpose()?)?,
    };
    let package = read(path)?;
    let admitted = match chitin::admit(&package) {
        Ok(a) => a,
        Err(e) => {
            if options.json {
                println!("{{\"file\":{},\"admitted\":false,\"reason\":{}}}", quote(path), quote(&e.to_string()));
            } else {
                eprintln!("{path}：{e}");
            }
            return Ok(4);
        }
    };
    let started = Instant::now();
    let ran = chitin_run::run(&admitted, &*system);
    let micros = started.elapsed().as_micros();
    let (code, word, message) = verdict(&ran);
    if options.json {
        println!(
            "{{\"file\":{},\"admitted\":true,\"check\":{},\"verdict\":\"{word}\",\"message\":{},\"steps\":{},\"bytes\":{},\"worst\":{},\"micros\":{micros}}}",
            quote(path),
            quote(&admitted.program().name),
            quote(&message),
            ran.steps,
            ran.bytes,
            admitted.steps()
        );
    } else {
        let text = match word {
            "pass" => "没有发现问题".to_string(),
            "hit" => format!("命中：{message}"),
            _ => format!("查不了：{message}"),
        };
        println!("{text}\n  花了 {} 步（最坏 {}），读进 {} 字节，{:.1} 毫秒", ran.steps, admitted.steps(), ran.bytes, micros as f64 / 1000.0);
    }
    Ok(code)
}

fn verdict(ran: &Ran) -> (u8, &'static str, String) {
    match &ran.outcome {
        Ok(Finding::Pass) => (0, "pass", String::new()),
        Ok(Finding::Hit(m)) => (1, "hit", m.to_string()),
        Ok(Finding::Skipped(m)) => (3, "skipped", m.to_string()),
        Err(stop) => (3, "stopped", stop.to_string()),
    }
}

/// 这台机器本身。两张表从 `--facts` 来；没给的话，用到它们的检查会说“查不了”。
#[cfg(target_os = "linux")]
fn here(facts: Option<Sandbox>) -> Result<Box<dyn System + Sync>, String> {
    let facts = facts.unwrap_or_default();
    let missing = |what: &str| format!("没有给出{what}（用 --facts）");
    Ok(Box::new(chitin_run::linux::Linux { listeners: facts.listeners.ok_or_else(|| missing("监听端口表")), procs: facts.procs.ok_or_else(|| missing("进程表")) }))
}

#[cfg(not(target_os = "linux"))]
fn here(_: Option<Sandbox>) -> Result<Box<dyn System + Sync>, String> {
    Err("只有在 Linux 上才能对着真的系统执行。在这里请用 --sandbox".into())
}

/// JSON 字符串。
fn quote(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out += "\\\"",
            '\\' => out += "\\\\",
            c if (c as u32) < 0x20 => out += &format!("\\u{:04x}", c as u32),
            c => out.push(c),
        }
    }
    out + "\""
}
