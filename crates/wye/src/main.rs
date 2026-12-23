//! `wye` 命令行：`wye check`（语法、类型、权限、预算）、`wye build`（检查完打成程序包）和 `wye parse`（只看语法）。

use std::process::ExitCode;

use wye_perms::Policy;
use wye_syntax::ast::{BudgetKind, ClauseKind, File};
use wye_syntax::{dump, Diag, Source};

const USAGE: &str = "\
Wye（Y 语言）命令行

用法：
  wye check <文件或目录>...          检查语法、类型、权限、预算。全部通过退出码是 0，有错是 1
  wye check --card <文件或目录>...   再把卡片印出来：这项检查能碰什么、会给出哪些结论、最坏花多少
  wye check --core <文件或目录>...   再把核心表示印出来（名字和类型都写明了的程序）
  wye check --policy <政策文件> <文件或目录>...
                                     再核对契约在不在这份政策允许的范围里
  wye build <文件> -o <程序包>       检查，然后打成节点上用的程序包（可以带 --policy）
  wye rust <文件>... -o <文件.rs>    检查，然后把探针（probe）写成 Rust，一个探针一个函数
  wye parse <文件或目录>...          只检查语法
  wye parse --ast <文件或目录>...    再把语法树印出来
  wye --version

  加 --json：结果印成 JSON（每个文件一行），给程序读
  给的是目录时，检查里面（不含子目录）所有的 .wye 文件

现在做到语法、类型、权限、预算这四层。通过说明：写法合语法、类型对得上、只调用了标准库里有的函数、
程序碰的文件和事实来源都写在契约里、结论只有卡片上列出的那几种；
每个循环都有上界、不会除以零、算术不会溢出，算出来的最坏步数和读进的字节数不超过契约里的预算。
这些都是写程序的这一侧查的，节点不靠它：程序包到了节点上，由几丁（chitin）从头再核对一遍，放行了才执行。";

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Parse,
    Check,
}

#[derive(Default)]
struct Options {
    /// `--ast` 或 `--core`。
    tree: bool,
    card: bool,
    json: bool,
    policy: Option<Policy>,
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("parse") => run(Mode::Parse, &args[1..]),
        Some("check") => run(Mode::Check, &args[1..]),
        Some("build") => build(&args[1..]),
        Some("rust") => rust(&args[1..]),
        Some("--version" | "-V") => {
            println!("wye {}", env!("CARGO_PKG_VERSION"));
            ExitCode::SUCCESS
        }
        Some("--help" | "-h" | "help") => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
        _ => {
            eprintln!("{USAGE}");
            ExitCode::from(2)
        }
    }
}

/// 一个文件通过之后要印的东西。
struct Passed {
    /// `check` 或者 `probe`。
    kind: &'static str,
    check: String,
    /// 一行话的说明。
    line: String,
    /// 整张卡片（只有 `wye check`）。
    card: Option<String>,
    /// 算出来的最坏情况：多少步、读进多少字节（只有 `wye check`）。
    worst: Option<(u64, u64)>,
    /// 语法树或核心表示。
    tree: Option<String>,
}

/// 不通过的话是（哪一层，报错）。
type Outcome = Result<Passed, (&'static str, Diag)>;

fn inspect(mode: Mode, text: &str, options: &Options) -> Outcome {
    // 解析、检查、把树印成文字都是递归的：整段放到 Wye 自己开的栈上做，不用主线程那 1 MB。
    let work = || {
        let file = wye_syntax::parse(text).map_err(|d| ("syntax", d))?;
        let check = file.check.name.name.clone();
        let kind = if file.check.probe { "probe" } else { "check" };
        if mode == Mode::Parse {
            return Ok(Passed { kind, check, line: summary(&file), card: None, worst: None, tree: options.tree.then(|| dump::file(&file).pretty(100)) });
        }
        let core = wye_types::check(&file).map_err(|d| ("types", d))?;
        let card = wye_perms::check(&core).map_err(|d| ("perms", d))?;
        let bounds = wye_bounds::check(&core).map_err(|d| ("bounds", d))?;
        if let Some(policy) = &options.policy {
            policy.check(&core.contract).map_err(|d| ("policy", d))?;
        }
        let worst = Some((bounds.steps(), bounds.bytes()));
        Ok(Passed { kind, check, line: wye_bounds::line(&card, &bounds), card: Some(wye_bounds::card(&card, &bounds)), worst, tree: options.tree.then(|| wye_core::print::program(&core).pretty(100)) })
    };
    wye_syntax::stack::on_own_stack(|| Ok(work())).unwrap_or_else(|d| Err(("env", d)))
}

/// 检查，打包，再拿几丁核对一遍自己打出来的包。
fn build(args: &[String]) -> ExitCode {
    let (mut input, mut output, mut policy) = (None, None, None);
    let mut rest = args.iter();
    while let Some(a) = rest.next() {
        let slot = match a.as_str() {
            "-o" => &mut output,
            "--policy" => &mut policy,
            flag if flag.starts_with('-') => {
                eprintln!("不认识的选项 {flag}\n\n{USAGE}");
                return ExitCode::from(2);
            }
            _ => {
                if input.replace(a).is_some() {
                    eprintln!("一次只打一个包\n\n{USAGE}");
                    return ExitCode::from(2);
                }
                continue;
            }
        };
        *slot = rest.next();
    }
    let (Some(input), Some(output)) = (input, output) else {
        eprintln!("要给出源文件和 -o <程序包>\n\n{USAGE}");
        return ExitCode::from(2);
    };
    let read = |path: &String| std::fs::read_to_string(path).map_err(|e| format!("读不了 {path}：{e}"));
    let done = (|| {
        let policy = policy.map(|p| read(p).and_then(|t| Policy::parse(&t).map_err(|e| format!("{p}：{e}")))).transpose()?;
        let text = read(input)?;
        let text = text.strip_prefix('\u{feff}').unwrap_or(&text);
        let (program, card, bounds) = wye_bounds::check_source(text, policy.as_ref()).map_err(|d| d.render(&Source::new(text), input))?;
        if program.is_probe() {
            return Err(format!("{} 是探针，打不成程序包：程序包是下发给节点的，里面只能是 check。探针用 wye rust 写成 Rust，编进程序里", program.name));
        }
        let package = wye_core::pack::encode(&program).ok_or(format!("程序太大：打出来的包超过了 {} KB", wye_core::pack::MAX_PACK / 1024))?;
        let admitted = chitin::admit(&package).map_err(|e| format!("前端放行了，几丁却没有。这是检查器的错，不是程序的错，请报告：{e}"))?;
        if (admitted.steps(), admitted.bytes()) != (bounds.steps(), bounds.bytes()) {
            return Err(format!("前端和几丁算出来的上限不一样（{} 步和 {} 步）。这是检查器的错，请报告", bounds.steps(), admitted.steps()));
        }
        std::fs::write(output, &package).map_err(|e| format!("写不了 {output}：{e}"))?;
        println!("打包  {input} → {output}（{} 字节）\n  check {}　{}", package.len(), program.name, wye_bounds::line(&card, &bounds));
        Ok(())
    })();
    match done {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::from(1)
        }
    }
}

/// 检查，过几丁，写成 Rust。
fn rust(args: &[String]) -> ExitCode {
    let (mut inputs, mut output) = (Vec::new(), None);
    let mut rest = args.iter();
    while let Some(a) = rest.next() {
        match a.as_str() {
            "-o" => output = rest.next(),
            flag if flag.starts_with('-') => {
                eprintln!("不认识的选项 {flag}\n\n{USAGE}");
                return ExitCode::from(2);
            }
            _ => inputs.push(a),
        }
    }
    let (false, Some(output)) = (inputs.is_empty(), output) else {
        eprintln!("要给出源文件和 -o <文件.rs>\n\n{USAGE}");
        return ExitCode::from(2);
    };
    let done = (|| {
        let (mut admitted, mut lines) = (Vec::new(), Vec::new());
        for input in &inputs {
            let text = std::fs::read_to_string(input).map_err(|e| format!("读不了 {input}：{e}"))?;
            let text = text.strip_prefix('\u{feff}').unwrap_or(&text);
            let (program, card, bounds) = wye_bounds::check_source(text, None).map_err(|d| d.render(&Source::new(text), input))?;
            lines.push(format!("  probe {}　{}", program.name, wye_bounds::line(&card, &bounds)));
            admitted.push(chitin::check(program).map_err(|e| format!("前端放行了，几丁却没有。这是检查器的错，不是程序的错，请报告：{e}"))?);
        }
        // 注释里只写文件名：路径在别的机器上不一样，会让生成的文件跟着变。
        let names: Vec<_> = inputs.iter().map(|p| std::path::Path::new(p.as_str()).file_name().unwrap_or_default().to_string_lossy()).collect();
        let sources: Vec<_> = names.iter().zip(&admitted).map(|(file, probe)| wye_rust::Source { file, probe }).collect();
        let code = wye_rust::generate(&sources)?;
        std::fs::write(output, code).map_err(|e| format!("写不了 {output}：{e}"))?;
        println!("生成  {output}\n{}", lines.join("\n"));
        Ok::<_, String>(())
    })();
    match done {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::from(1)
        }
    }
}

fn run(mode: Mode, args: &[String]) -> ExitCode {
    let usage_error = |msg: String| {
        eprintln!("{msg}\n\n{USAGE}");
        ExitCode::from(2)
    };
    let tree_flag = if mode == Mode::Parse { "--ast" } else { "--core" };
    let (mut options, mut files) = (Options::default(), Vec::new());
    let mut rest = args.iter();
    while let Some(a) = rest.next() {
        match a.as_str() {
            "--json" => options.json = true,
            flag if flag == tree_flag => options.tree = true,
            "--card" if mode == Mode::Check => options.card = true,
            "--policy" if mode == Mode::Check => {
                let Some(path) = rest.next() else { return usage_error("--policy 后面要给政策文件".to_string()) };
                let text = match std::fs::read_to_string(path) {
                    Ok(text) => text,
                    Err(e) => {
                        eprintln!("错误：读不了政策文件 {path}：{e}");
                        return ExitCode::from(2);
                    }
                };
                match Policy::parse(&text) {
                    Ok(policy) => options.policy = Some(policy),
                    Err(e) => {
                        eprintln!("错误：{path}：{e}");
                        return ExitCode::from(2);
                    }
                }
            }
            flag if flag.starts_with("--") => return usage_error(format!("不认识的选项 {flag}")),
            path => match expand(path) {
                Ok(found) => files.extend(found),
                Err(e) => {
                    eprintln!("错误：{e}");
                    return ExitCode::from(2);
                }
            },
        }
    }
    if files.is_empty() {
        return usage_error("没有给出要检查的文件".to_string());
    }
    let (passed, layers) = match (mode, &options.policy) {
        (Mode::Parse, _) => ("语法通过".to_string(), "[\"syntax\"]"),
        (Mode::Check, None) => ("通过（语法、类型、权限、预算）".to_string(), "[\"syntax\",\"types\",\"perms\",\"bounds\"]"),
        (Mode::Check, Some(p)) => (format!("通过（语法、类型、权限、预算、{}政策）", if p.name.is_empty() { String::new() } else { format!("{}的", p.name) }), "[\"syntax\",\"types\",\"perms\",\"bounds\",\"policy\"]"),
    };
    let mut failed = false;
    for name in &files {
        let text = match std::fs::read(name).map_err(|e| e.to_string()).and_then(|b| String::from_utf8(b).map_err(|_| "不是 UTF-8 编码的文本".to_string())) {
            // Windows 上的编辑器和 PowerShell 存 UTF-8 时常在文件头加一个看不见的标记（BOM）。
            // 它是文件的存法，不是程序的一部分：在这里去掉。别处出现的照旧报错。
            Ok(text) => text.strip_prefix('\u{feff}').map(str::to_string).unwrap_or(text),
            Err(e) => {
                failed = true;
                if options.json {
                    println!("{{\"file\":{},\"ok\":false,\"error\":{{\"message\":{}}}}}", quote(name), quote(&format!("读不了文件：{e}")));
                } else {
                    eprintln!("错误：读不了 {name}：{e}\n");
                }
                continue;
            }
        };
        match inspect(mode, &text, &options) {
            Ok(p) if options.json => {
                let card = p.card.as_deref().map_or(String::new(), |c| format!(",\"card\":{}", quote(c)));
                let worst = p.worst.map_or(String::new(), |(steps, bytes)| format!(",\"worst\":{{\"steps\":{steps},\"bytes\":{bytes}}}"));
                println!("{{\"file\":{},\"ok\":true,\"{}\":{},\"passed\":{layers}{worst}{card}}}", quote(name), p.kind, quote(&p.check));
            }
            Ok(p) => {
                println!("{passed}  {name}\n  {} {}　{}", p.kind, p.check, p.line);
                if let (true, Some(card)) = (options.card, &p.card) {
                    println!("\n{}", indent(card));
                }
                if let Some(tree) = &p.tree {
                    println!("{tree}\n");
                }
            }
            Err((layer, diag)) => {
                failed = true;
                let src = Source::new(&text);
                if options.json {
                    println!("{{\"file\":{},\"ok\":false,\"layer\":\"{layer}\",\"error\":{}}}", quote(name), diag_json(&diag, &src));
                } else {
                    eprintln!("{}", diag.render(&src, name));
                }
            }
        }
    }
    if failed {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

fn indent(text: &str) -> String {
    text.lines().map(|l| if l.is_empty() { "\n".to_string() } else { format!("  {l}\n") }).collect()
}

/// 参数是目录时换成里面的 .wye 文件（按名字排好）；是文件就原样返回，读不读得了留给后面报。
fn expand(path: &str) -> Result<Vec<String>, String> {
    if !std::path::Path::new(path).is_dir() {
        return Ok(vec![path.to_string()]);
    }
    let entries = std::fs::read_dir(path).map_err(|e| format!("读不了目录 {path}：{e}"))?;
    let mut found: Vec<String> = entries
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.is_file() && p.extension().is_some_and(|x| x == "wye"))
        .map(|p| p.to_string_lossy().into_owned())
        .collect();
    if found.is_empty() {
        return Err(format!("目录 {path} 里没有 .wye 文件"));
    }
    found.sort();
    Ok(found)
}

/// `wye parse` 用的一行话：只是把契约照着念出来，没有做任何核对。
fn summary(file: &File) -> String {
    let mut parts = Vec::new();
    for clause in &file.check.contract {
        parts.push(match &clause.kind {
            ClauseKind::Reads(paths) => format!("读 {}", paths.iter().map(|p| p.value.as_str()).collect::<Vec<_>>().join("、")),
            ClauseKind::Stats(paths) => format!("看属性 {}", paths.iter().map(|p| p.value.as_str()).collect::<Vec<_>>().join("、")),
            ClauseKind::Sees(facts) => format!("看事实 {}", facts.iter().map(|f| f.name.as_str()).collect::<Vec<_>>().join("、")),
            ClauseKind::Budget(items) => items
                .iter()
                .map(|i| match i.kind {
                    BudgetKind::Steps => format!("最多 {} 步", i.value),
                    BudgetKind::Bytes => format!("最多 {} 字节", i.value),
                })
                .collect::<Vec<_>>()
                .join("，"),
            ClauseKind::Total => "一定终止".to_string(),
        });
    }
    let contract = if parts.is_empty() { "没有写契约".to_string() } else { parts.join("；") };
    format!("声明（只看了语法，没有核对）：{contract}")
}

fn diag_json(diag: &Diag, src: &Source) -> String {
    let (from, to) = (src.pos(diag.span.start), src.pos(diag.span.end));
    let hint = diag.hint.as_deref().map_or("null".to_string(), quote);
    // 错在函数里时，多一项：是照着哪一次调用算出来的。别的时候没有这一项。
    let via = diag.via.map_or(String::new(), |call| {
        let at = src.pos(call.start);
        format!(",\"via\":{{\"line\":{},\"col\":{}}}", at.line, at.col)
    });
    format!("{{\"line\":{},\"col\":{},\"endLine\":{},\"endCol\":{},\"message\":{},\"hint\":{hint}{via}}}", from.line, from.col, to.line, to.col, quote(&diag.msg))
}

/// JSON 字符串。
fn quote(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out += "\\\"",
            '\\' => out += "\\\\",
            '\n' => out += "\\n",
            '\r' => out += "\\r",
            '\t' => out += "\\t",
            c if (c as u32) < 0x20 => out += &format!("\\u{:04x}", c as u32),
            c => out.push(c),
        }
    }
    out + "\""
}
