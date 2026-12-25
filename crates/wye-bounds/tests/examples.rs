//! `wye/examples/*.wye`：17 个样例四层都过，预算是按算出来的最坏情况写的，少给一步都过不了。

use std::path::{Path, PathBuf};

use wye_bounds::{check, check_source, measure, Measured};
use wye_core::ir::Limit;
use wye_perms::Policy;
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

/// 每个样例最坏要多少步、读进多少字节。价目表或者算法一变，这张表就会对不上：
/// 那时要回头看的是 `wye_core::cost` 和 README 4.3，不是把新数字抄进来了事。
/// 01、07、10 这三个数是对着价目表用手算过的（算式在 `rules.rs` 里同样写法的测试旁边）；其余的是钉在这里防止悄悄变化。
const WORST: [(&str, u64, u64); 17] = [
    // 最后一个用了数组：64K 的文件，加上数组的 224 字节（变量 parts 一份，collect 交出来的那个值一份，各 7 × 16）。
    ("01_file_exists.wye", 69, 0),
    ("02_file_contains.wye", 8_280, 256 << 10),
    ("03_file_lacks.wye", 8_285, 256 << 10),
    ("04_file_mode.wye", 86, 0),
    ("05_port_listening.wye", 15_427, 0),
    ("06_process_running.wye", 53_699, 0),
    ("07_ssh_password_login.wye", 5_615_718, 256 << 10),
    ("08_uid0_accounts.wye", 6_045_807, 256 << 10),
    ("09_empty_password.wye", 8_142_959, 256 << 10),
    ("10_database_ports_exposed.wye", 20_547, 0),
    ("11_password_max_days.wye", 11_600_004, 256 << 10),
    ("12_root_password_ssh.wye", 16_113_895, 512 << 10),
    ("13_ssh_root_login_effective.wye", 9_056_602, 128 << 10),
    ("14_tmp_mount_options.wye", 6_690_890, 16 << 10),
    ("15_password_warn_age.wye", 8_274_707, 32 << 10),
    ("16_local_port_range.wye", 2_792_670, 64 << 10),
    ("17_system_account_shell.wye", 7_180_478, (64 << 10) + 224),
];

#[test]
fn every_example_has_a_worst_case_and_a_budget_that_covers_it() {
    let all = examples();
    assert_eq!(all.len(), 17);
    let policy = sample_policy();
    for ((name, text), (want_name, steps, bytes)) in all.iter().zip(WORST) {
        assert_eq!(name, want_name);
        let (program, card, bounds) = check_source(text, Some(&policy)).unwrap_or_else(|d| panic!("{}", d.render(&Source::new(text), name)));
        assert_eq!((bounds.steps(), bounds.bytes()), (steps, bytes), "{name}");
        assert_eq!(measure(&program), Ok(Measured { steps, bytes }), "{name}");
        // 只有最后一个样例要靠变量之间的关系：它带着一条理由。别的一条都不带——原来算得出来的，现在照原样算。
        assert_eq!(program.proofs.len(), usize::from(name.starts_with("16_")), "{name}");
        // 预算够用，但不是随手写个大数：不到最坏情况的一倍半。
        assert!(bounds.budget_steps() >= steps && bounds.budget_steps() < steps + steps / 2, "{name}: 最坏 {steps} 步，预算 {}", bounds.budget_steps());
        // 读文件的样例写了 bytes，而且正好是读取上限的总和；不读文件的没写。
        // 用了数组的另加数组占的那一点，预算往上取到整 K。
        match bounds.arrays() {
            0 => assert_eq!(bounds.budget_bytes(), (bytes > 0).then_some(bytes), "{name}"),
            arrays => {
                assert_eq!((arrays, name.as_str()), (224, "17_system_account_shell.wye"));
                assert_eq!(bounds.budget_bytes(), Some(bytes.next_multiple_of(1 << 10)), "{name}");
            }
        }
        // 卡片是一行一行的普通文字，上面不再有“还没有核对”。
        let full = wye_bounds::card(&card, &bounds);
        assert!(full.chars().all(|c| c == '\n' || !c.is_control()) && !full.contains("还没有核对"), "{name}");
    }
}

#[test]
fn the_published_sample_has_this_card() {
    let (_, text) = examples().into_iter().find(|(n, _)| n.starts_with("07_")).unwrap();
    let (_, card, bounds) = check_source(&text, None).unwrap();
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

上限（已核对：最坏情况也不会超过）
  步数：最坏 5,615,718 步，预算 6,000,000 步
  内存：最多读进 256 KB 文件内容，预算 256 KB
  一定终止：循环都有上界；不会除以零，算术不会溢出
";
    assert_eq!(wye_bounds::card(&card, &bounds), want);
    assert_eq!(wye_bounds::line(&card, &bounds), "读 /etc/ssh/sshd_config；3 种结论；最坏 5,615,718 步（预算 6,000,000）；读进 256 KB（预算 256 KB）；一定终止");
}

/// `examples/fixes/` 里的两项修复。最坏步数是对着价目表用手算的：
///
/// - `account_files…`：两句 `let … else`，各是语句 1、调用 1、路径 1、碰系统 64、模式 2、else 里 4（语句、return、调用、说明），
///   一共 73 × 2；最后的 `if`：if 1、`||` 1、两个变量 2、两支里贵的那一支 3（else 那个块是一个节点，里面调用 1、说明 1）。146 + 7 = 153。
/// - `crontab…`：第一句 `let`：语句 1、match 1、调用 1、路径 1、碰系统 64、三支的模式各 2、最贵的一支 3（return、调用、说明）、`let` 的模式 1，共 78；
///   `if`：语句 1、if 1、条件 5 个节点、里面那句 4，共 11；最后的 match：67、模式 6、一支 2，共 75。78 + 11 + 75 = 164。
#[test]
fn the_fixes_have_a_worst_case_and_this_card() {
    let policy = sample_policy();
    let read = |name: &str| std::fs::read_to_string(dir().join("fixes").join(name)).unwrap();
    for (name, steps, budget) in [("account_files_world_writable.wye", 153, 300), ("crontab_world_writable.wye", 164, 200)] {
        let (program, _, bounds) = check_source(&read(name), Some(&policy)).unwrap_or_else(|d| panic!("{name}: {}", d.msg));
        assert!(program.is_fix() && program.proofs.is_empty(), "{name}");
        assert_eq!((bounds.steps(), bounds.bytes(), bounds.budget_steps(), bounds.budget_bytes()), (steps, 0, budget, None), "{name}");
        assert_eq!(measure(&program), Ok(Measured { steps, bytes: 0 }), "{name}");
    }
    assert_eq!(std::fs::read_dir(dir().join("fixes")).unwrap().count(), 2);
    let (_, card, bounds) = check_source(&read("crontab_world_writable.wye"), None).unwrap();
    let want = "\
修复 crontab_world_writable

会改的东西（已核对：程序能做的动作就是这些，每一样最多做一次）
  去掉“其他用户可写”：/etc/crontab

能看的东西（已核对：程序用到的就是这些，不多不少）
  看属性：/etc/crontab

做不了的事
  别的文件一律不看、不改；不能改内容、不能删东西、不能放宽权限、不能联网、不能执行命令

怎么撤回（执行它的程序守的规矩，不是这里核对的）
  动手之前记下原样。只有给出“改了”，改动才留下，同时交出撤回的凭据；给出别的结论或者中途停下，已经做的都改回去

会给出的结论（已核对：只有这 5 种；读到的内容不会出现在结论里）
  改了：/etc/crontab 不再让其他用户写
  不用改：没有 /etc/crontab
  不用改：/etc/crontab 本来就不让其他用户写
  没改成：看不了 /etc/crontab 的权限
  没改成：改不了 /etc/crontab 的权限

上限（已核对：最坏情况也不会超过）
  步数：最坏 164 步，预算 200 步
  内存：不读文件
  一定终止：循环都有上界；不会除以零，算术不会溢出
";
    assert_eq!(wye_bounds::card(&card, &bounds), want);
    assert_eq!(wye_bounds::line(&card, &bounds), "修复；会去掉 /etc/crontab 的“其他用户可写”；看属性 /etc/crontab；5 种结论；最坏 164 步（预算 200）；不读文件；一定终止");
    // 政策不让改的，四层都过了也不行。
    let elsewhere = read("crontab_world_writable.wye").replace("/etc/crontab", "/boot/crontab");
    assert!(check_source(&elsewhere, None).is_ok());
    assert!(check_source(&elsewhere, Some(&policy)).unwrap_err().msg.contains("不允许"));
}

/// 在核心表示上把预算改小一点、或者把 total 去掉，都过不了。
/// 几丁将来要守的就是这一条：核心表示里的预算被人动过，必须看得出来。
#[test]
fn any_budget_below_the_worst_case_is_caught() {
    for (name, text) in examples() {
        let mut program = wye_types::check_source(&text).unwrap();
        wye_bounds::prove(&mut program).unwrap();
        let bounds = check(&program).unwrap_or_else(|d| panic!("{name}: {}", d.msg));
        let at = program.at;
        let mut tried = 0;
        let mut refuse = |what: &str, change: &dyn Fn(&mut wye_core::ir::Program), said: &str| {
            let mut changed = program.clone();
            change(&mut changed);
            let Err(d) = check(&changed) else { panic!("{name}: {what}，居然还能通过") };
            assert!(d.msg.contains(said), "{name}: {what}：{}", d.msg);
            tried += 1;
        };
        refuse("步数少给一步", &|p| p.contract.steps = Some(Limit { value: bounds.steps() - 1, at }), "契约只给了");
        refuse("步数给 0", &|p| p.contract.steps = Some(Limit { value: 0, at }), "契约只给了 0 步");
        refuse("不写步数", &|p| p.contract.steps = None, "没有写步数预算");
        refuse("不写 total", &|p| p.contract.total = false, "没有写 total");
        if bounds.bytes() > 0 {
            refuse("内存少给一个字节", &|p| p.contract.bytes = Some(Limit { value: bounds.bytes() - 1, at }), "契约只给了");
            refuse("不写内存", &|p| p.contract.bytes = None, "没有写内存预算");
        }
        assert!(tried >= 4);
        // 正好给到最坏情况是可以的。
        let mut exact = program.clone();
        exact.contract.steps = Some(Limit { value: bounds.steps(), at });
        assert_eq!(check(&exact).map(|b| b.budget_steps()), Ok(bounds.steps()), "{name}");
    }
}

/// 把读取的上限改大，预算就不够了：`max:` 后面的数字是预算的一部分。
#[test]
fn reading_more_needs_a_bigger_budget() {
    let mut tried = 0;
    for (name, text) in examples() {
        for (from, to) in [("max: 256K", "max: 512K"), ("max: 256K", "max: 257K")] {
            if !text.contains(from) {
                continue;
            }
            tried += 1;
            let Err(d) = check_source(&text.replacen(from, to, 1), None) else { panic!("{name}: 把 {from} 改成 {to}，居然还能通过") };
            assert!(d.msg.contains("契约只给了"), "{name}: {}", d.msg);
        }
    }
    assert!(tried >= 14, "{tried}");
}

/// 把每个样例在每个位置截断、删一个字符、换一个字符：四层检查加上政策，只能是通过或报错，不能崩。
#[test]
fn mangled_input_is_rejected_not_crashed_on() {
    let swaps = ['{', '}', '(', ')', '"', '\\', ';', '|', '=', '0', '_', ',', '\n', ':', '.', '!', 'x', 'S', '/', '*', ' ', '9', '-', '+', '%'];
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
                    let Ok(mut program) = wye_types::check_source(&v) else { continue };
                    if wye_perms::check_on_this_stack(&program).is_err() {
                        continue;
                    }
                    reached += 1;
                    // 找理由的那一遍吃的也是这些改坏的程序：同样只能是找到或者找不到，不能崩。
                    wye_bounds::prove_on_this_stack(&mut program);
                    // 不看契约也算得出来的，和契约比完还是那个数。
                    let measured = wye_bounds::measure_on_this_stack(&program);
                    match wye_bounds::check_on_this_stack(&program) {
                        Ok(bounds) => {
                            passed += 1;
                            assert_eq!(measured, Ok(Measured { steps: bounds.steps(), bytes: bounds.bytes() }), "{name} @{i}");
                            assert!(bounds.steps() >= 1 && bounds.steps() <= bounds.budget_steps(), "{name} @{i}");
                            let _ = policy.check(&program.contract);
                        }
                        Err(diag) => {
                            assert!(diag.span.start <= diag.span.end && diag.span.end as usize <= v.len(), "{name} @{i}: span out of range");
                            assert!(!diag.msg.is_empty() && diag.hint.is_some(), "{name} @{i}: {}", diag.msg);
                            let _ = diag.render(&Source::new(&v), &name);
                        }
                    }
                }
            }
        }
        Ok((tried, reached, passed))
    });
    let (tried, reached, passed) = counts.unwrap();
    // 过了前三层的大多是只动了注释的；其余的里面，有一部分会被这一层拦住（改了预算、改了读取的上限、删掉了 total）。
    assert!(tried > 20_000 && reached > 500 && passed > 200 && reached - passed > 50, "{tried} tried, {reached} reached this layer, {passed} passed");
}
