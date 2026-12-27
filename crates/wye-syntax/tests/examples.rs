//! `wye/examples/*.wye`：17 个样例都要解析通过；再拿它们当种子，确认解析器对任何输入都不会崩。

use std::path::{Path, PathBuf};

use wye_syntax::ast::ClauseKind;
use wye_syntax::{dump, parse, Source};

fn examples() -> Vec<(String, String)> {
    let dir: PathBuf = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let mut out: Vec<(String, String)> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "wye"))
        .map(|p| (p.file_name().unwrap().to_string_lossy().into_owned(), std::fs::read_to_string(&p).unwrap()))
        .collect();
    out.sort();
    out
}

#[test]
fn all_examples_parse() {
    let all = examples();
    assert_eq!(all.len(), 21, "六种旧检查各一个，七个旧格式做不了的，一个用函数的，一个函数带契约的，一个要靠变量之间的关系才算得出来的，一个用数组和下标的，一个用泛型函数的，一个要靠循环不变式的，一个按字节看文字的，一个自己定义类型的");
    for (name, text) in &all {
        let file = parse(text).unwrap_or_else(|d| panic!("{}", d.render(&Source::new(text), name)));
        let c = &file.check;
        assert!(c.contract.iter().any(|k| k.kind == ClauseKind::Total), "{name}: 每个样例都声明 total");
        assert!(c.contract.iter().any(|k| matches!(k.kind, ClauseKind::Budget(_))), "{name}: 每个样例都声明 budget");
        assert!(c.contract.iter().any(|k| matches!(k.kind, ClauseKind::Reads(_) | ClauseKind::Stats(_) | ClauseKind::Sees(_))), "{name}: 每个样例都要碰点什么");
        // 整个 check 的范围就是从 check 到最后一个 }。
        assert!(text[c.span.start as usize..].starts_with("check") && text[..c.span.end as usize].ends_with('}'), "{name}");
        // 前六个是旧格式能做的，后六个是旧格式做不了的：注释里写明了。
        let old = name.as_str() < "07";
        assert_eq!(text.starts_with("// 旧格式能做"), old, "{name}");
        assert_eq!(text.starts_with("// 旧格式做不了"), !old, "{name}");
    }
}

#[test]
fn the_published_sample_has_the_published_shape() {
    // 官网上印的就是这个程序。语法改了，这里会先响。
    let (_, text) = examples().into_iter().find(|(n, _)| n.starts_with("07_")).unwrap();
    let got = dump::file(&parse(&text).unwrap()).compact();
    let want = concat!(
        "(check ssh_password_login (-> Finding) (reads \"/etc/ssh/sshd_config\") (budget (steps 6000000) (bytes 262144)) (total) (block ",
        "(let-else (Ok text) (call fs::read \"/etc/ssh/sshd_config\" (max: 262144)) (block (return (call Finding::skipped \"读不到文件\")))) ",
        "(for line (.lines text) (block (let line (.trim line)) (value (if (&& (.starts_with line \"PasswordAuthentication\") (.ends_with line \"yes\")) ",
        "(block (return (call Finding::hit \"sshd 允许密码登录\"))))))) ",
        "(value (call Finding::pass))))"
    );
    assert_eq!(got, want);
}

/// 解析器要吃模型写的、甚至是有人故意构造的输入：可以拒绝，不能崩。
/// 把每个样例在每个位置截断、删一个字符、换一个字符，全部喂进去。
#[test]
fn mangled_input_is_rejected_not_crashed_on() {
    let swaps = ['{', '}', '(', ')', '"', '\\', ';', '|', '=', '0', '_', '，', '\n', '\0', 'é'];
    let mut tried = 0usize;
    // 几万次解析放在同一条自己开的线程上做，不用每次都开一条。
    let done = wye_syntax::stack::on_own_stack(|| {
        for (name, text) in examples() {
            let cuts: Vec<usize> = text.char_indices().map(|(i, _)| i).collect();
            for (n, &i) in cuts.iter().enumerate() {
                let next = cuts.get(n + 1).copied().unwrap_or(text.len());
                let mut variants = vec![text[..i].to_string(), format!("{}{}", &text[..i], &text[next..])];
                variants.push(format!("{}{}{}", &text[..i], swaps[n % swaps.len()], &text[next..]));
                for v in variants {
                    tried += 1;
                    if let Err(diag) = parse(&v) {
                        assert!(diag.span.start <= diag.span.end && diag.span.end as usize <= v.len(), "{name} @{i}: span out of range");
                        assert!(!diag.msg.is_empty());
                        let _ = diag.render(&Source::new(&v), &name);
                    }
                }
            }
        }
        Ok(tried)
    });
    let tried = done.unwrap();
    assert!(tried > 20_000, "only {tried} variants tried");
}
