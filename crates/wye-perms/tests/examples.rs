//! `wye/examples/*.wye`：19 个样例都守自己的契约，而且契约不宽不窄——改动契约里任何一项，检查都过不了。

use std::path::{Path, PathBuf};

use wye_core::ir::{At, Grant, Program};
use wye_perms::{check, check_source, Policy};
use wye_syntax::Source;

fn dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples")
}

fn examples() -> Vec<(String, String)> {
    let mut out: Vec<(String, String)> = std::fs::read_dir(dir())
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "wye"))
        .map(|p| (p.file_name().unwrap().to_string_lossy().into_owned(), std::fs::read_to_string(&p).unwrap()))
        .collect();
    out.sort();
    out
}

fn sample_policy() -> Policy {
    Policy::parse(&std::fs::read_to_string(dir().join("sample.policy")).unwrap()).unwrap()
}

#[test]
fn all_examples_keep_their_contracts() {
    let all = examples();
    assert_eq!(all.len(), 19);
    let policy = sample_policy();
    for (name, text) in &all {
        let (program, card) = check_source(text, Some(&policy)).unwrap_or_else(|d| panic!("{}", d.render(&Source::new(text), name)));
        assert_eq!(card.name(), program.name);
        // 每个样例都碰点什么、都至少有“命中”和“没有发现问题”两种结论。
        assert!(!card.grants().is_empty(), "{name}");
        assert!(card.outcomes().len() >= 2 && card.outcomes().len() <= 8, "{name}: {:?}", card.outcomes());
        // 卡片是一行一行的普通文字。
        assert!(card.text().chars().all(|c| c == '\n' || !c.is_control()), "{name}");
    }
}

#[test]
/// 这一层的卡片：上限那一段只是照着契约念，标着“还没有核对”。核对过的整张卡片在 `wye-bounds` 的测试里。
fn the_published_sample_has_this_card() {
    let (_, text) = examples().into_iter().find(|(n, _)| n.starts_with("07_")).unwrap();
    let (_, card) = check_source(&text, None).unwrap();
    let want = "\
检查 ssh_password_login

能碰的东西（已核对：程序用到的就是这些，不多不少）
  读内容：/etc/ssh/sshd_config

碰不了的东西
  别的文件一律看不了；不能写、不能联网、不能执行命令

会给出的结论（已核对：只有这 3 种；读到的内容不会出现在结论里）
  命中：sshd 允许密码登录
  查不了：读不到文件
  没有发现问题

声明的上限（还没有核对）
  最多 6,000,000 步；最多占用 256 KB 内存；一定终止
";
    assert_eq!(card.text(), want);
    assert_eq!(card.line(), "读 /etc/ssh/sshd_config；3 种结论；声明的上限（还没有核对）：最多 6,000,000 步、最多占用 256 KB 内存、一定终止");
}

/// 契约不宽不窄：在核心表示上把契约改掉任何一项——去掉一个权限、多加一个、读和看互换——都过不了。
/// 几丁将来要守的就是这一条：核心表示里的权限被人动过，必须看得出来。
#[test]
fn any_change_to_a_contract_is_caught() {
    let extra = |path: &str| Grant { path: path.to_string(), at: At::default() };
    let mut tried = 0;
    for (name, text) in examples() {
        let program = wye_types::check_source(&text).unwrap();
        assert!(check(&program).is_ok(), "{name}");
        let mut changed: Vec<(String, Program)> = Vec::new();
        let mut with = |what: String, change: &dyn Fn(&mut Program)| {
            let mut p = program.clone();
            change(&mut p);
            changed.push((what, p));
        };
        for i in 0..program.contract.reads.len() {
            with(format!("去掉 reads 第 {i} 项"), &|p| drop(p.contract.reads.remove(i)));
            with(format!("reads 第 {i} 项降成 stats"), &|p| {
                let g = p.contract.reads.remove(i);
                p.contract.stats.push(g);
            });
            with(format!("reads 第 {i} 项换一个路径"), &|p| p.contract.reads[i].path.push('2'));
        }
        for i in 0..program.contract.stats.len() {
            with(format!("去掉 stats 第 {i} 项"), &|p| drop(p.contract.stats.remove(i)));
            with(format!("stats 第 {i} 项升成 reads"), &|p| {
                let g = p.contract.stats.remove(i);
                p.contract.reads.push(g);
            });
        }
        with("多读一个文件".into(), &|p| p.contract.reads.push(extra("/etc/shadow-")));
        with("多看一个文件".into(), &|p| p.contract.stats.push(extra("/etc/gshadow")));
        with("端口表的权限反过来".into(), &|p| p.contract.ports = if p.contract.ports.is_some() { None } else { Some(At::default()) });
        with("进程表的权限反过来".into(), &|p| p.contract.procs = if p.contract.procs.is_some() { None } else { Some(At::default()) });
        for (what, p) in &changed {
            tried += 1;
            assert!(check(p).is_err(), "{name}: {what}，居然还能通过");
        }
    }
    assert!(tried >= 12 * 5, "{tried}");
}

/// 反过来，在程序里把任何一个路径换掉，也过不了。
#[test]
fn any_change_to_a_path_in_the_program_is_caught() {
    let mut tried = 0;
    for (name, text) in examples() {
        for call in ["fs::read(\"", "fs::exists(\"", "fs::mode(\""] {
            for (at, _) in text.match_indices(call) {
                // 引号里面的那一段，从 start 到 end。
                let start = at + call.len();
                let end = start + text[start..].find('"').unwrap();
                for other in ["/etc/shadow-", "/proc/1/environ", "/"] {
                    let changed = format!("{}{other}{}", &text[..start], &text[end..]);
                    tried += 1;
                    let Err(d) = check_source(&changed, None) else { panic!("{name}: 把 {} 换成 {other}，居然还能通过", &text[start..end]) };
                    assert!(d.msg.contains("契约") || d.msg.contains("路径"), "{name}: {}", d.msg);
                }
            }
        }
    }
    assert!(tried >= 30, "{tried}");
}

/// 把每个样例在每个位置截断、删一个字符、换一个字符：三层检查加上政策，只能是通过或报错，不能崩。
#[test]
fn mangled_input_is_rejected_not_crashed_on() {
    let swaps = ['{', '}', '(', ')', '"', '\\', ';', '|', '=', '0', '_', ',', '\n', ':', '.', '!', 'x', 'S', '/', '*', ' '];
    let policy = sample_policy();
    let counts = wye_syntax::stack::on_own_stack(|| {
        let (mut tried, mut reached, mut passed) = (0usize, 0usize, 0usize);
        for (name, text) in examples() {
            let cuts: Vec<usize> = text.char_indices().map(|(i, _)| i).collect();
            for (n, &i) in cuts.iter().enumerate() {
                let next = cuts.get(n + 1).copied().unwrap_or(text.len());
                let variants = [text[..i].to_string(), format!("{}{}", &text[..i], &text[next..]), format!("{}{}{}", &text[..i], swaps[n % swaps.len()], &text[next..])];
                for v in variants {
                    tried += 1;
                    let Ok(program) = wye_types::check_source(&v) else { continue };
                    reached += 1;
                    match check(&program).and_then(|card| policy.check(&program.contract).map(|()| card)) {
                        Ok(card) => {
                            passed += 1;
                            assert!(!card.text().is_empty());
                        }
                        Err(diag) => {
                            assert!(diag.span.start <= diag.span.end && diag.span.end as usize <= v.len(), "{name} @{i}: span out of range");
                            assert!(!diag.msg.is_empty());
                            let _ = diag.render(&Source::new(&v), &name);
                        }
                    }
                }
            }
        }
        Ok((tried, reached, passed))
    });
    let (tried, reached, passed) = counts.unwrap();
    // 大多数乱改过的程序过不了前两层；过得了的里面，有一部分会被这一层拦住（比如改了路径里的一个字符）。
    assert!(tried > 20_000 && reached > 1_500 && passed > 500 && reached - passed > 300, "{tried} tried, {reached} reached this layer, {passed} passed");
}
