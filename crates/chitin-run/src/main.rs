//! `chitin`：节点上的命令行。核对一个程序包，或者核对完再执行。里面没有前端的任何代码。

use std::process::ExitCode;
use std::time::Instant;

use chitin::Admitted;
use chitin_run::{Change, Finding, Fixed, Hands, Outcome, Ran, Sandbox, System};

const USAGE: &str = "\
几丁（Chitin）：Wye 程序包的检查器和解释器

用法：
  chitin check <程序包>...                 重新核对类型、权限、终止、预算
  chitin run [--facts <文件>] <程序包>     核对，然后在这台机器上执行（只在 Linux 上）
  chitin run --sandbox <文件> <程序包>     核对，然后在一套摆出来的环境里执行，不碰这台机器
  chitin fix [--facts <文件>] <程序包>     核对，然后在这台机器上执行一项修复：会真的改（只在 Linux 上）
  chitin fix --sandbox <文件> <程序包>     核对，然后在一套摆出来的环境里执行修复，不碰这台机器
  chitin undo <凭据>...                    把修复留下的改动改回去（凭据是 fix 印出来的那几行）
  chitin --version

  加 --json：结果印成一行 JSON

  --facts 的文件给出监听端口表和进程表（检查自己不去扫）；--sandbox 的文件还给出文件。每行一项：
    port 22 any sshd    decoy 2323 any trap    proc 1234 nginx
    mode /etc/shadow 0640    file /etc/motd hello\\n    frozen /etc/motd

  修复只有给出“改了”才把改动留下，同时印出撤回的凭据；给出别的结论或者中途停下，已经做的都改回去。
  凭据等于“把去掉的那几位加回去”的许可，照原样留好，别给不该有它的人。
  run 不执行修复，fix 不执行检查。

退出码：0 没有发现问题（check：全部放行；fix：改了或者不用改；undo：都改回去了）；1 命中；3 查不了（fix：没改成或者中途停下）；
        4 几丁不放行；5 有改动该改回去却没能改回去；2 用法不对或者读不了文件";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let result = match args.first().map(String::as_str) {
        Some("check") => check(&args[1..]),
        Some("run") => run(&args[1..]),
        Some("fix") => fix(&args[1..]),
        Some("undo") => undo(&args[1..]),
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
    let mut parts: Vec<String> = [paths("会去掉“其他用户可写”", &c.tightens), paths("会去掉 SUID、SGID 位", &c.demotes), paths("读", &c.reads), paths("看属性", &c.stats)].into_iter().flatten().collect();
    parts.extend(c.ports.map(|_| "看监听端口表".to_string()));
    parts.extend(c.procs.map(|_| "看进程表".to_string()));
    if parts.is_empty() {
        parts.push("不碰系统".to_string());
    }
    parts.push(format!("最坏 {} 步（预算 {}）", a.steps(), c.steps.map_or(0, |l| l.value)));
    parts.push(format!("最多读进 {} 字节", a.bytes()));
    format!("{}{}：{}", if a.program().is_fix() { "修复 " } else { "" }, a.program().name, parts.join("；"))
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
    if admitted.program().is_fix() {
        return Err(format!("{path} 是一项修复，会改东西：run 不执行它，用 chitin fix"));
    }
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

/// 执行一项修复。
fn fix(args: &[String]) -> Result<u8, String> {
    let options = options(args, true)?;
    let [path] = options.files.as_slice() else { return Err("一次只跑一个程序包".into()) };
    let sandbox = |path: &str| {
        let text = String::from_utf8(read(path)?).map_err(|_| format!("{path} 不是 UTF-8 编码的文本"))?;
        Sandbox::parse(&text).map_err(|e| format!("{path}：{e}"))
    };
    let mut hands: Box<dyn Hands + Send> = match (&options.sandbox, &options.facts) {
        (Some(_), Some(_)) => return Err("--facts 和 --sandbox 只能给一个".into()),
        (Some(path), None) => Box::new(sandbox(path)?),
        (None, facts) => hands_here(facts.as_deref().map(sandbox).transpose()?)?,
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
    if !admitted.program().is_fix() {
        return Err(format!("{path} 是一项检查，不是修复：用 chitin run"));
    }
    let started = Instant::now();
    let fixed = chitin_run::fix(&admitted, &mut *hands);
    let micros = started.elapsed().as_micros();
    let (code, word, message) = fixed_verdict(&fixed);
    if options.json {
        let kept: Vec<String> = fixed.kept.iter().map(|c| quote(&c.token())).collect();
        let stuck: Vec<String> = fixed.stuck.iter().map(|(c, why)| format!("{{\"change\":{},\"why\":{}}}", quote(&c.token()), quote(why))).collect();
        println!(
            "{{\"file\":{},\"admitted\":true,\"fix\":{},\"verdict\":\"{word}\",\"message\":{},\"steps\":{},\"worst\":{},\"kept\":[{}],\"undone\":{},\"stuck\":[{}],\"micros\":{micros}}}",
            quote(path),
            quote(&admitted.program().name),
            quote(&message),
            fixed.steps,
            admitted.steps(),
            kept.join(","),
            fixed.undone,
            stuck.join(",")
        );
    } else {
        let text = match word {
            "done" => format!("改了：{message}"),
            "nothing" => format!("不用改：{message}"),
            "failed" => format!("没改成：{message}"),
            "reverted" => format!("没改成，改回去了：{message}"),
            _ => format!("中途停下：{message}"),
        };
        println!("{text}");
        if word == "done" {
            println!("  留下 {} 处改动。要改回去，把下面的凭据给 chitin undo：", fixed.kept.len());
            for change in &fixed.kept {
                println!("    {}", change.token());
            }
        } else if fixed.undone > 0 {
            println!("  做了的 {} 处改动已经改回去了", fixed.undone);
        }
        for (change, why) in &fixed.stuck {
            println!("  没能改回去：{}（{why}）", change.token());
        }
        println!("  花了 {} 步（最坏 {}），{:.1} 毫秒", fixed.steps, admitted.steps(), micros as f64 / 1000.0);
    }
    Ok(code)
}

fn fixed_verdict(fixed: &Fixed) -> (u8, &'static str, String) {
    let (code, word, message) = match &fixed.outcome {
        Ok(Outcome::Done(m)) => (0, "done", m.to_string()),
        Ok(Outcome::Nothing(m)) => (0, "nothing", m.to_string()),
        Ok(Outcome::Failed(m)) => (3, "failed", m.to_string()),
        Ok(Outcome::Reverted(m)) => (3, "reverted", m.to_string()),
        Err(stop) => (3, "stopped", stop.to_string()),
    };
    (if fixed.stuck.is_empty() { code } else { 5 }, word, message)
}

/// 把修复留下的改动改回去。
fn undo(args: &[String]) -> Result<u8, String> {
    if args.is_empty() {
        return Err(format!("没有给出凭据\n\n{USAGE}"));
    }
    let changes: Vec<Change> = args.iter().map(|t| Change::parse(t).ok_or(format!("这不是一份凭据：{t}"))).collect::<Result<_, _>>()?;
    let mut hands = hands_here(Some(Sandbox::default()))?;
    let stuck = chitin_run::undo(&mut *hands, &changes);
    for change in changes.iter().rev() {
        match stuck.iter().find(|(c, _)| c == change) {
            Some((_, why)) => println!("没能改回去：{}（{why}）", change.path),
            None => println!("改回去了：{}（权限位 {:o}）", change.path, change.before),
        }
    }
    Ok(if stuck.is_empty() { 0 } else { 5 })
}

/// 这台机器本身，带着手。
#[cfg(target_os = "linux")]
fn hands_here(facts: Option<Sandbox>) -> Result<Box<dyn Hands + Send>, String> {
    let facts = facts.unwrap_or_default();
    let missing = |what: &str| format!("没有给出{what}（用 --facts）");
    Ok(Box::new(chitin_run::linux::Linux { listeners: facts.listeners.ok_or_else(|| missing("监听端口表")), procs: facts.procs.ok_or_else(|| missing("进程表")) }))
}

#[cfg(not(target_os = "linux"))]
fn hands_here(_: Option<Sandbox>) -> Result<Box<dyn Hands + Send>, String> {
    Err("只有在 Linux 上才能对着真的系统动手。在这里请用 chitin fix --sandbox".into())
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
