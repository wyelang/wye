//! `wye` 命令行：`wye check`（语法、类型、权限、预算）、`wye build`（检查完打成程序包）和 `wye parse`（只看语法）。

use std::process::ExitCode;

use wye_perms::Policy;
use wye_syntax::ast::{BudgetKind, ClauseKind, File, Parsed};
use wye_syntax::{dump, modules, Diag, Found, Sources};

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
                                     （探针用了公理的话，加 --axioms <模块路径> 说去哪里找它们，默认 super::axioms）
  wye native <文件>... -o <文件.o>   检查，然后把探针直接写成 x86-64 机器码，不经过 Rust：出来的是给链接器的文件
                                     （ELF），一个探针一个函数 wye_<名字>。加 --layout 印出结果怎么摆
  wye native <文件> --exe -o <程序>  同上，出来的是一个自己就能跑的 Linux 程序：命令行上给它文字，它印出结果
  wye trust <文件或目录>...          检查，然后印出可信基清单：哪些是核对过的，哪些是信着的；
                                     程序用到的公理（axiom）一条一条列在里面
  wye parse <文件或目录>...          只检查语法
  wye parse --ast <文件或目录>...    再把语法树印出来
  wye --version

  加 --json：结果印成 JSON（每个文件一行），给程序读
  给的是目录时，检查里面（不含子目录）所有的 .wye 文件

  程序可以用别的文件里的函数：在最前面写 use text::{field}; 用的是同一个目录下 text.wye 里的函数 field。
  只放函数的文件是模块，单独 check 它查语法、类型、权限；带契约的函数（参数上写了 max，或者写了 requires、ensures，或者收一个缓冲区）
  在这里就单独核对预算，别的函数花多少步，在用到它的程序里算

  文件里写的可以是一项检查（check，只看不改）、一个探针（probe，什么都不碰）或者一项修复（fix，会改东西：
  能做的动作写在契约的 tightens、demotes 里，每一样最多做一次，卡片上列的就是全部）

现在做到语法、类型、权限、预算这四层。通过说明：写法合语法、类型对得上、只调用了标准库里有的函数、
程序碰的文件和事实来源都写在契约里、结论只有卡片上列出的那几种；
每个循环都有上界、不会除以零、算术不会溢出，算出来的最坏步数和读进的字节数不超过契约里的预算。
这些都是写程序的这一侧查的，节点不靠它：程序包到了节点上，由几丁（chitin）从头再核对一遍，放行了才执行。";

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Parse,
    Check,
    /// 和 `Check` 一样查，通过了印的是可信基清单。
    Trust,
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
        Some("trust") => run(Mode::Trust, &args[1..]),
        Some("build") => build(&args[1..]),
        Some("rust") => rust(&args[1..]),
        Some("native") => native(&args[1..]),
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
    /// `check`、`probe`，或者 `module`（只放函数的文件）。
    kind: &'static str,
    check: String,
    /// 一行话的说明。
    line: String,
    /// 整张卡片（只有 `wye check`）。
    card: Option<String>,
    /// 可信基清单（只有 `wye trust`；模块没有）。
    trust: Option<String>,
    /// 算出来的最坏情况：多少步、读进多少字节（只有 `wye check`）。
    worst: Option<(u64, u64)>,
    /// 程序带着几条理由：有的地方是靠变量之间的关系才算得出来的。
    proofs: usize,
    /// 其中有几条循环不变式：循环里改着的数，靠它才说得清。
    invariants: usize,
    /// 语法树或核心表示。
    tree: Option<String>,
}

/// 不通过的话是（哪一层，报错）。
type Outcome = Result<Passed, (&'static str, Diag)>;

/// 模块的找法：和 `main` 同一个目录下的 `名字.wye`。名字是 `use` 里的一个词，出不了这个目录。
fn beside(main: &str) -> impl Fn(&str) -> Option<Found> + Sync {
    // 照着给的路径原样接：报错里印出来的，和用户写的是同一种写法。
    let dir = main.rfind(['/', '\\']).map_or(String::new(), |i| main[..=i].to_string());
    move |name| {
        let file = format!("{dir}{name}.wye");
        // 只读普通文件（Windows 上 `con`、`nul` 这样的名字是设备）。
        if !std::path::Path::new(&file).is_file() {
            return None;
        }
        // 不是 UTF-8 的照样交出去：让解析器指着那个读不懂的字报错，比说“找不到”明白。
        let text = String::from_utf8_lossy(&std::fs::read(&file).ok()?).into_owned();
        Some(Found { file, text: text.strip_prefix('\u{feff}').map(str::to_string).unwrap_or(text) })
    }
}

/// 文件名去掉目录和 `.wye`：这个文件是模块的话，这就是它的名字。
fn stem(path: &str) -> &str {
    let file = path.rfind(['/', '\\']).map_or(path, |i| &path[i + 1..]);
    file.strip_suffix(".wye").unwrap_or(file)
}

/// 检查一个文件。它引入的模块读进 `sources` 里，报错时印得出是哪个文件的哪一行。
fn inspect(mode: Mode, sources: &mut Sources, options: &Options) -> Outcome {
    let path = sources.main().name.clone();
    let find = beside(&path);
    // 解析、检查、把树印成文字都是递归的：整段放到 Wye 自己开的栈上做，不用主线程那 1 MB。
    let mut work = || {
        let file = match wye_syntax::parse_any(stem(&path), &sources.main().text).map_err(|d| ("syntax", d))? {
            Parsed::Program(file) => file,
            Parsed::Module(module) => {
                let name = module.name.clone();
                if !modules::is_name(&name) {
                    // 模块里至少有一个函数或者一个类型：指着最前面的那一个。
                    let first = module.funcs.iter().map(|f| f.span).chain(module.types.iter().map(|t| t.span)).min_by_key(|s| s.start).unwrap_or_default();
                    let what = if module.funcs.is_empty() { "类型" } else { "函数" };
                    let d = Diag::new(first, format!("这个文件只有{what}，是一个模块；可是 `{name}` 不能当模块的名字")).hint("模块的名字就是文件名去掉 .wye：小写字母开头，只用小写字母、数字和下划线。改一下文件名；要是本来想写一项检查，加上 check");
                    return Err(("syntax", d));
                }
                let names: Vec<&str> = module.funcs.iter().map(|f| f.name.name.as_str()).collect();
                let types: Vec<&str> = module.types.iter().map(|t| t.name.name.as_str()).collect();
                let listed = match (types.len(), names.len()) {
                    (0, n) => format!("{n} 个函数：{}", names.join("、")),
                    (t, 0) => format!("{t} 个类型：{}", types.join("、")),
                    (t, n) => format!("{t} 个类型：{}；{n} 个函数：{}", types.join("、"), names.join("、")),
                };
                if mode == Mode::Parse {
                    return Ok(Passed { kind: "module", check: name, line: listed, card: None, trust: None, worst: None, proofs: 0, invariants: 0, tree: options.tree.then(|| dump::module(&module).pretty(100)) });
                }
                let others = modules::load(&module.uses, sources, &find).map_err(|d| ("syntax", d))?;
                // 模块没有自己的核心表示：它的函数是接进用到它的程序里的。这里的是一个没有程序体的空壳。
                let mut shell = wye_types::module_program(&module, &others).map_err(|d| ("types", d))?;
                wye_perms::functions(&shell.funcs).map_err(|d| ("perms", d))?;
                wye_bounds::prove(&mut shell).map_err(|d| ("env", d))?;
                // 带契约的函数不用等到有人调用：参数最多是什么样写在契约里，现在就能核对。
                let own = format!("{name}::");
                let alone: Vec<String> = (wye_bounds::functions(&shell).map_err(|d| ("bounds", d))?.iter())
                    .filter_map(|(func, steps)| func.strip_prefix(&own).map(|func| format!("{func} 调用一次最多 {} 步", wye_perms::card::thousands(*steps))))
                    .collect();
                let line = match alone.len() {
                    _ if names.is_empty() => listed,
                    0 => format!("{listed}（花多少步，在用到它们的程序里算）"),
                    n if n == names.len() => format!("{listed}（都带契约，已单独核对：{}）", alone.join("，")),
                    _ => format!("{listed}（带契约的已单独核对：{}；其余的花多少步，在用到它们的程序里算）", alone.join("，")),
                };
                return Ok(Passed { kind: "module", check: name, line, card: None, trust: None, worst: None, proofs: shell.proofs.len(), invariants: shell.invariants.len(), tree: None });
            }
        };
        let check = file.check.name.name.clone();
        let kind = if file.check.probe {
            "probe"
        } else if file.check.fix {
            "fix"
        } else {
            "check"
        };
        if mode == Mode::Parse {
            return Ok(Passed { kind, check, line: summary(&file), card: None, trust: None, worst: None, proofs: 0, invariants: 0, tree: options.tree.then(|| dump::file(&file).pretty(100)) });
        }
        // 模块里的语法错也算语法这一层。
        let loaded = modules::load(&file.uses, sources, &find).map_err(|d| ("syntax", d))?;
        let mut core = wye_types::check_with(&file, &loaded).map_err(|d| ("types", d))?;
        let card = wye_perms::check(&core).map_err(|d| ("perms", d))?;
        // 范围说不清、变量之间的关系说得清的地方，先把理由找出来；过不过，照着理由核对了才算。
        wye_bounds::prove(&mut core).map_err(|d| ("env", d))?;
        let bounds = wye_bounds::check(&core).map_err(|d| ("bounds", d))?;
        if let Some(policy) = &options.policy {
            policy.check(&core.contract).map_err(|d| ("policy", d))?;
        }
        let worst = Some((bounds.steps(), bounds.bytes()));
        let trust = (mode == Mode::Trust).then(|| wye_bounds::trust(&core, &card, &bounds));
        Ok(Passed { kind, check, line: wye_bounds::line(&card, &bounds), card: Some(wye_bounds::card(&card, &bounds)), trust, worst, proofs: core.proofs.len(), invariants: core.invariants.len(), tree: options.tree.then(|| wye_core::print::program(&core).pretty(100)) })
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
        let mut sources = Sources::new(input.as_str(), text.strip_prefix('\u{feff}').unwrap_or(&text));
        // 引入的函数接进程序里再打包：包里没有“模块”，节点看到的和把函数写在这个文件里是一样的。
        let (program, card, bounds) = wye_bounds::check_sources(&mut sources, &beside(input), policy.as_ref()).map_err(|d| d.render_in(&sources))?;
        if program.is_probe() {
            return Err(format!("{} 是探针，打不成程序包：程序包是下发给节点的，里面只能是 check 或 fix。探针用 wye rust 写成 Rust，编进程序里", program.name));
        }
        let package = wye_core::pack::encode(&program).ok_or(format!("程序太大：打出来的包超过了 {} KB", wye_core::pack::MAX_PACK / 1024))?;
        let admitted = chitin::admit(&package).map_err(|e| format!("前端放行了，几丁却没有。这是检查器的错，不是程序的错，请报告：{e}"))?;
        if (admitted.steps(), admitted.bytes()) != (bounds.steps(), bounds.bytes()) {
            return Err(format!("前端和几丁算出来的上限不一样（{} 步和 {} 步）。这是检查器的错，请报告", bounds.steps(), admitted.steps()));
        }
        std::fs::write(output, &package).map_err(|e| format!("写不了 {output}：{e}"))?;
        println!("打包  {input} → {output}（{} 字节）\n  {} {}　{}", package.len(), if program.is_fix() { "fix" } else { "check" }, program.name, wye_bounds::line(&card, &bounds));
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
    let (mut inputs, mut output, mut axioms) = (Vec::new(), None, None);
    let mut rest = args.iter();
    while let Some(a) = rest.next() {
        match a.as_str() {
            "-o" => output = rest.next(),
            "--axioms" => axioms = rest.next(),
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
            let mut sources = Sources::new(input.as_str(), text.strip_prefix('\u{feff}').unwrap_or(&text));
            let (program, card, bounds) = wye_bounds::check_sources(&mut sources, &beside(input), None).map_err(|d| d.render_in(&sources))?;
            lines.push(format!("  probe {}　{}", program.name, wye_bounds::line(&card, &bounds)));
            admitted.push(chitin::check(program).map_err(|e| format!("前端放行了，几丁却没有。这是检查器的错，不是程序的错，请报告：{e}"))?);
        }
        // 注释里只写文件名：路径在别的机器上不一样，会让生成的文件跟着变。
        let names: Vec<_> = inputs.iter().map(|p| std::path::Path::new(p.as_str()).file_name().unwrap_or_default().to_string_lossy()).collect();
        let sources: Vec<_> = names.iter().zip(&admitted).map(|(file, probe)| wye_rust::Source { file, probe }).collect();
        let code = wye_rust::generate_with(&sources, axioms.map_or(wye_rust::AXIOMS, String::as_str))?;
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

/// 检查，过几丁，直接写成机器码。
fn native(args: &[String]) -> ExitCode {
    let (mut inputs, mut output, mut exe, mut layout) = (Vec::new(), None, false, false);
    let mut rest = args.iter();
    while let Some(a) = rest.next() {
        match a.as_str() {
            "-o" => output = rest.next(),
            "--exe" => exe = true,
            "--layout" => layout = true,
            flag if flag.starts_with('-') => {
                eprintln!("不认识的选项 {flag}\n\n{USAGE}");
                return ExitCode::from(2);
            }
            _ => inputs.push(a),
        }
    }
    let (false, Some(output)) = (inputs.is_empty(), output) else {
        eprintln!("要给出源文件和 -o <输出文件>\n\n{USAGE}");
        return ExitCode::from(2);
    };
    if exe && inputs.len() > 1 {
        eprintln!("一个程序里只放一个探针：--exe 一次只给一个源文件\n\n{USAGE}");
        return ExitCode::from(2);
    }
    let done = (|| {
        let (mut made, mut lines) = (Vec::new(), Vec::new());
        for input in &inputs {
            let text = std::fs::read_to_string(input).map_err(|e| format!("读不了 {input}：{e}"))?;
            let mut sources = Sources::new(input.as_str(), text.strip_prefix('\u{feff}').unwrap_or(&text));
            let (program, card, bounds) = wye_bounds::check_sources(&mut sources, &beside(input), None).map_err(|d| d.render_in(&sources))?;
            let line = wye_bounds::line(&card, &bounds);
            let admitted = chitin::check(program).map_err(|e| format!("前端放行了，几丁却没有。这是检查器的错，不是程序的错，请报告：{e}"))?;
            let native = wye_native::compile(&admitted)?;
            let size = wye_perms::card::thousands;
            lines.push(format!("  probe {}　{line}", native.name));
            lines.push(format!("    {}：机器码 {} 字节，最多用栈 {} 字节，结果占 {} 个字", if exe { "入口".to_string() } else { format!("函数 wye_{}", native.name) }, size(native.code.len() as u64), size(native.stack), native.out_words));
            if layout {
                lines.extend(wye_native::layout(&native.ret)?.lines().map(|l| format!("    {l}")));
            }
            if exe {
                let failed = match native.ret {
                    wye_core::ty::Ty::Result(..) => "；给出 Err 的时候什么也不写，以 3 结束",
                    wye_core::ty::Ty::Option(..) => "；给出 None 的时候什么也不写，以 3 结束",
                    _ => "",
                };
                if wye_native::reads_input(&native) {
                    lines.extend(native.outs.iter().map(|out| format!("    从标准输入读，把写进 {} 的字节写到标准输出{failed}", out.name)));
                } else {
                    lines.extend(native.outs.iter().map(|out| format!("    结果后面接着印出写进 {} 的东西", out.name)));
                }
                if native.stack > wye_native::MAX_OWN_STACK {
                    lines.push("    要的栈比系统给的那一块的一半还多：程序自己带着一块栈，一进来就换过去".into());
                }
            }
            for (i, out) in native.outs.iter().enumerate().filter(|_| !exe) {
                lines.push(format!("    要外面给的缓冲区 {}（第三个参数指着的第 {i} 个地址）：{} 字节", out.name, size(out.words * 8)));
                if layout {
                    lines.extend(wye_native::layout_out(out)?.lines().map(|l| format!("    {l}")));
                }
            }
            for called in &native.outside {
                lines.push(format!("    要外面给的函数 wye_axiom_{}(args, out)：给它 {} 个字，它交 {} 个字；它用的栈不算在上面", called.name, called.arg_words, called.out_words));
                if layout {
                    lines.push("      args 指着的：".into());
                    lines.extend(wye_native::layout_args(&called.params)?.lines().map(|l| format!("      {l}")));
                    lines.push("      out 指着的：".into());
                    lines.extend(wye_native::layout(&called.ret)?.lines().map(|l| format!("      {l}")));
                }
            }
            made.push(native);
        }
        let file = if exe { wye_native::executable(&made[0])? } else { wye_native::object(&made)? };
        std::fs::write(output, &file).map_err(|e| format!("写不了 {output}：{e}"))?;
        // 能跑的程序要有“可执行”这一位。Windows 上没有这回事，文件拿到 Linux 上要自己 chmod +x。
        #[cfg(unix)]
        if exe {
            use std::os::unix::fs::PermissionsExt;
            std::fs::set_permissions(output, std::fs::Permissions::from_mode(0o755)).map_err(|e| format!("改不了 {output} 的权限：{e}"))?;
        }
        println!("生成  {output}（{}，x86-64，{} 字节；直接出的机器码，没有经过 Rust）\n{}", if exe { "Linux 程序" } else { "给链接器的文件" }, wye_perms::card::thousands(file.len() as u64), lines.join("\n"));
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
            "--policy" if mode != Mode::Parse => {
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
    // 模块没有契约：预算和政策都轮不到它。
    const MODULE: (&str, &str) = ("通过（语法、类型、权限）", "[\"syntax\",\"types\",\"perms\"]");
    let (passed, layers) = match (mode, &options.policy) {
        (Mode::Parse, _) => ("语法通过".to_string(), "[\"syntax\"]"),
        (Mode::Check | Mode::Trust, None) => ("通过（语法、类型、权限、预算）".to_string(), "[\"syntax\",\"types\",\"perms\",\"bounds\"]"),
        (Mode::Check | Mode::Trust, Some(p)) => (format!("通过（语法、类型、权限、预算、{}政策）", if p.name.is_empty() { String::new() } else { format!("{}的", p.name) }), "[\"syntax\",\"types\",\"perms\",\"bounds\",\"policy\"]"),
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
        let mut sources = Sources::new(name.as_str(), text);
        let outcome = inspect(mode, &mut sources, &options);
        let (passed, layers) = match &outcome {
            Ok(p) if p.kind == "module" && mode != Mode::Parse => (MODULE.0, MODULE.1),
            _ => (passed.as_str(), layers),
        };
        match outcome {
            Ok(p) if options.json => {
                let card = p.card.as_deref().map_or(String::new(), |c| format!(",\"card\":{}", quote(c)));
                let trust = p.trust.as_deref().map_or(String::new(), |t| format!(",\"trust\":{}", quote(t)));
                let worst = p.worst.map_or(String::new(), |(steps, bytes)| format!(",\"worst\":{{\"steps\":{steps},\"bytes\":{bytes}}}"));
                // 带着理由的才有这一项。
                let proofs = match (p.proofs, p.invariants) {
                    (0, _) => String::new(),
                    (proofs, 0) => format!(",\"proofs\":{proofs}"),
                    (proofs, invariants) => format!(",\"proofs\":{proofs},\"invariants\":{invariants}"),
                };
                println!("{{\"file\":{},\"ok\":true,\"{}\":{},\"passed\":{layers}{worst}{proofs}{card}{trust}}}", quote(name), p.kind, quote(&p.check));
            }
            Ok(p) => {
                println!("{passed}  {name}\n  {} {}　{}", p.kind, p.check, p.line);
                match (p.proofs, p.invariants) {
                    (0, _) => {}
                    (proofs, 0) => println!("  带着 {proofs} 条理由：有的地方是靠变量之间的关系算出来的，节点上的几丁会照着理由再核对一遍"),
                    (proofs, invariants) => println!("  带着 {proofs} 条理由、{invariants} 条循环不变式：有的地方是靠循环里一直成立的关系算出来的，节点上的几丁会照着再核对一遍"),
                }
                if let (true, Some(card)) = (options.card, &p.card) {
                    println!("\n{}", indent(card));
                }
                match &p.trust {
                    Some(trust) => println!("\n{}", indent(trust)),
                    // 模块没有清单：它的函数是接进用到它的程序里的，要信什么看那个程序的。
                    None if mode == Mode::Trust => println!("  模块没有自己的可信基清单：它的函数接进哪个程序，就看那个程序的\n"),
                    None => {}
                }
                if let Some(tree) = &p.tree {
                    println!("{tree}\n");
                }
            }
            Err((layer, diag)) => {
                failed = true;
                if options.json {
                    println!("{{\"file\":{},\"ok\":false,\"layer\":\"{layer}\",\"error\":{}}}", quote(name), diag_json(&diag, &sources));
                } else {
                    eprintln!("{}", diag.render_in(&sources));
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
            ClauseKind::Tightens(paths) => format!("会去掉 {} 的“其他用户可写”", paths.iter().map(|p| p.value.as_str()).collect::<Vec<_>>().join("、")),
            ClauseKind::Demotes(paths) => format!("会去掉 {} 的 SUID、SGID 位", paths.iter().map(|p| p.value.as_str()).collect::<Vec<_>>().join("、")),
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

fn diag_json(diag: &Diag, sources: &Sources) -> String {
    let ((file, from), (_, to)) = (sources.pos(diag.span.start), sources.pos(diag.span.end));
    // 错在引入的模块里时，多一项：是哪个文件。错在程序自己的文件里时没有这一项，行列说的就是它。
    let other = |offset: u32, name: &str| if sources.in_main(offset) { String::new() } else { format!("\"file\":{},", quote(name)) };
    let hint = diag.hint.as_deref().map_or("null".to_string(), quote);
    // 错在函数里时，多一项：是照着哪一次调用算出来的。别的时候没有这一项。
    let via = diag.via.map_or(String::new(), |call| {
        let (caller, at) = sources.pos(call.start);
        format!(",\"via\":{{{}\"line\":{},\"col\":{}}}", other(call.start, &caller.name), at.line, at.col)
    });
    format!("{{{}\"line\":{},\"col\":{},\"endLine\":{},\"endCol\":{},\"message\":{},\"hint\":{hint}{via}}}", other(diag.span.start, &file.name), from.line, from.col, to.line, to.col, quote(&diag.msg))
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
