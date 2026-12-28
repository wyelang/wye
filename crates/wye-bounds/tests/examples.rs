//! `wye/examples/*.wye`：21 个样例四层都过，预算是按算出来的最坏情况写的，少给一步都过不了。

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
const WORST: [(&str, u64, u64); 21] = [
    // 第 17 个用了数组：64K 的文件，加上数组的 224 字节（变量 parts 一份，collect 交出来的那个值一份，各 7 × 16）。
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
    ("18_password_hash_and_min_days.wye", 4_245_746, 32 << 10),
    ("19_root_login_written_twice.wye", 2_644_127, (64 << 10) + (8 << 10)),
    // 第 20 个按字节看文字：256 行的数组和第 19 个一样大（两份，各 256 × 16）。
    ("20_odd_account_names.wye", 682_075, (64 << 10) + (8 << 10)),
    // 第 21 个用了自己定义的类型：它们不占账上的内存（没有数组），步数里造一个值、取一个成员各是一步。
    ("21_privileged_group_members.wye", 7_418_049, 64 << 10),
];

#[test]
fn every_example_has_a_worst_case_and_a_budget_that_covers_it() {
    let all = examples();
    assert_eq!(all.len(), 21);
    let policy = sample_policy();
    for ((name, text), (want_name, steps, bytes)) in all.iter().zip(WORST) {
        assert_eq!(name, want_name);
        let (program, card, bounds) = check_source(text, Some(&policy)).unwrap_or_else(|d| panic!("{}", d.render(&Source::new(text), name)));
        assert_eq!((bounds.steps(), bounds.bytes()), (steps, bytes), "{name}");
        assert_eq!(measure(&program), Ok(Measured { steps, bytes }), "{name}");
        // 只有三个样例要靠变量之间的关系：16 带着一条理由，19 带着三条理由和一条循环不变式，
        // 20 带着一条（`name[i]` 不越界：i 比 `name.len()` 小）。
        // 别的一条都不带——原来算得出来的，现在照原样算。
        let carried = match &name[..3] {
            "16_" => (1, 0, false),
            "19_" => (3, 1, true),
            "20_" => (1, 0, false),
            _ => (0, 0, false),
        };
        assert_eq!((program.proofs.len(), program.invariants.len(), program.moving), carried, "{name}");
        // 预算够用，但不是随手写个大数：不到最坏情况的一倍半。
        assert!(bounds.budget_steps() >= steps && bounds.budget_steps() < steps + steps / 2, "{name}: 最坏 {steps} 步，预算 {}", bounds.budget_steps());
        // 读文件的样例写了 bytes，而且正好是读取上限的总和；不读文件的没写。
        // 用了数组的另加数组占的那一点，预算往上取到整 K。
        match bounds.arrays() {
            0 => assert_eq!(bounds.budget_bytes(), (bytes > 0).then_some(bytes), "{name}"),
            arrays => {
                assert!(matches!((arrays, name.as_str()), (224, "17_system_account_shell.wye") | (8192, "19_root_login_written_twice.wye" | "20_odd_account_names.wye")), "{name}: {arrays}");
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

/// 用了公理的探针 `examples/probes/allow_line.wye`：公理在卡片上、一行话里、可信基清单里都看得到。
///
/// 最坏步数是对着价目表用手算的，一共 248 步外加扫文字的 20804 粒：
///
/// - 头一句 `let … else`：语句 1、两个调用 2、变量 1、文字 1、模式 2、else 里 3（语句、return、None），共 10 步；
///   `trim` 扫 63 + 4096 粒，`strip_prefix` 扫 63 + 4096 + 6 粒（两段文字都算）。
/// - 第二句：语句 1、调用 1、变量 1、文字 1、模式 4、else 里 3，共 11 步；`split_once` 扫 63 + 4096 粒。
/// - `let net`：语句 1、模式 1、调用 1、变量 1，共 4 步；扫 63 + 4096 粒。
/// - `if net == "all"`：语句 1、if 1、比较 3、里面那句 4，共 9 步；比的时候扫 63 + 4096 + 3 粒。
/// - `let bits`：语句 1、模式 1、调用 1、参数 1，**加上公理自己说的 200 步**，共 204 步——给它的文字多长都是这个数。
/// - `if bits < 0`：语句 1、if 1、比较 3、里面那句 3，共 8 步；最后的 `Some(bits)` 2 步。
#[test]
fn a_probe_that_trusts_an_axiom_says_so_everywhere() {
    let text = std::fs::read_to_string(dir().join("probes").join("allow_line.wye")).unwrap();
    let (program, card, bounds) = check_source(&text, None).unwrap_or_else(|d| panic!("{}", d.msg));
    let steps = (248 * 64 + 5 * 63 + 5 * 4096 + 6 + 3u64).div_ceil(64);
    assert_eq!((steps, bounds.steps(), bounds.bytes(), bounds.budget_steps()), (574, 574, 0, 600));
    assert_eq!(measure(&program), Ok(Measured { steps, bytes: 0 }));
    assert_eq!(program.axioms().count(), 1);
    assert_eq!(card.axioms().len(), 1);
    let axiom = "host_bits(net: Str max 4K) -> Int，保证 result >= -1 && result <= 128，每次调用记 200 步";
    assert_eq!(card.axioms()[0].line(), axiom);
    let want = format!(
        "\
探针 allow_line

给它
  一段文字，最长 4 KB

还你
  Option<Int>（里面的文字都是从给它的文字里切出来的，或者写在程序里的）

信着的东西（没有核对：这几个函数是程序外面的代码；它们保证什么、一次花多少步，是程序里写的，没有谁查过）
  {axiom}

碰不了的东西
  探针自己什么都不碰：不看文件、端口、进程，不能写、不能联网、不能执行命令。上面那几个外面的函数做什么，这里管不了

上限（已核对：最坏情况也不会超过）
  步数：最坏 574 步，预算 600 步
  内存：不读文件
  一定终止：循环都有上界；不会除以零，算术不会溢出
  公理不在里面：它们的步数是照程序里写的数记的；外面的代码实际花多少、会不会停，这里核对不了
"
    );
    assert_eq!(wye_bounds::card(&card, &bounds), want);
    assert_eq!(wye_bounds::line(&card, &bounds), "探针，输入最长 4 KB，给出 Option<Int>；自己什么都不碰，信着 1 条公理（host_bits）；最坏 574 步（预算 600）；不读文件；一定终止（公理照写的数记）");
    let want = format!(
        "\
可信基清单：探针 allow_line

核对过的（写程序的一侧查一遍；几丁照自己的那份规则从头再查一遍，两边都过了才算）
  类型对得上；调用的只有标准库里有的函数，和下面列出的公理
  探针自己什么都不碰：不看文件、端口、进程，不能写、不能联网、不能执行命令
  每一处调用公理，给的参数都满足它写的要求（文字不超过 max，数在 requires 的范围里）
  每个循环都有上界；不会除以零，算术不会溢出
  最坏 574 步，不超过预算 600 步；不读文件
    （这个步数里，公理是照程序里写的数记的，见下面）

信着的：检查器和执行的一方
  几丁：核对程序的那份代码。它有错，上面“核对过的”就不作数
  价目表和标准库表：一步是什么、每个函数记多少步、标准库里有哪些函数
  把探针翻成 Rust 的代码，和它带的那一小段运行时（不经过 Rust、直接出机器码的，换成出机器码的那份代码）：探针是编进别的程序里执行的，翻错了没有第二道拦着

信着的：这个程序自己带来的
  公理 1 条：程序外面的代码，函数体不在这里，没有谁核对过。下面每一行都是程序里写的，照着信的：
    {axiom}
  执行时看得住的：它交出来的值是不是说好的那种、在不在保证的范围里。不是的话，这一次调用没有结果
  看不住的：它实际花多少步、会不会停、碰了什么。这几样只能去读那段代码

信着的：别人的
  编译检查器和执行的一方的 Rust 编译器和标准库；操作系统内核；硬件
  用这个探针的程序：给它什么文字、拿它的结果做什么，都是那个程序的事

没有人保证的
  这个探针解析得对不对。检查器只管它不越权、会停、不超预算；逻辑对不对，要读程序
"
    );
    assert_eq!(wye_bounds::trust(&program, &card, &bounds), want);

    // 没有用公理的程序，清单里照样有“这个程序自己带来的”那一段，写明没有；卡片和一行话里一个“公理”都不出现。
    for (name, text) in examples() {
        let (program, card, bounds) = check_source(&text, None).unwrap();
        let listed = wye_bounds::trust(&program, &card, &bounds);
        assert!(listed.contains("\n信着的：这个程序自己带来的\n  没有。它没有用公理：除了标准库，不调用程序外面的任何代码\n"), "{name}\n{listed}");
        assert!(listed.contains(&format!("最坏 {} 步，不超过预算", group(bounds.steps()))), "{name}\n{listed}");
        assert!(!wye_bounds::card(&card, &bounds).contains("公理") && !wye_bounds::line(&card, &bounds).contains("公理"), "{name}");
        // 碰了系统的，清单里说得出是哪几个函数替它碰的。
        assert_eq!(listed.contains("替程序碰系统的那一层（这个程序用到 "), !card.grants().is_empty(), "{name}");
    }
    // 两条公理：各占一行，先后照程序里写的。
    let two = "axiom fn first(t: Str max 64) -> Bool budget steps 3; axiom fn second(n: Int) -> Int requires n >= 0 && n <= 9 ensures result >= n budget steps 4;
        probe p(line: Str max 64) -> Int budget steps 100 total { if first(line) { second(3) } else { 0 } }";
    let (program, card, bounds) = check_source(two, None).unwrap_or_else(|d| panic!("{}", d.msg));
    let lines: Vec<String> = card.axioms().iter().map(|a| a.line()).collect();
    assert_eq!(lines, ["first(t: Str max 64) -> Bool，每次调用记 3 步", "second(n: Int) -> Int，要求 n >= 0 && n <= 9，保证 n <= result，每次调用记 4 步"]);
    assert!(wye_bounds::line(&card, &bounds).contains("信着 2 条公理（first、second）"));
    let listed = wye_bounds::trust(&program, &card, &bounds);
    assert!(listed.contains(&format!("  公理 2 条：程序外面的代码，函数体不在这里，没有谁核对过。下面每一行都是程序里写的，照着信的：\n    {}\n    {}\n", lines[0], lines[1])), "{listed}");
}

/// 公理交出文字的探针 `examples/probes/proxy_pass_line.wye`（S17）：卡片上“还你”那一行不再说文字都是切出来的，
/// 清单里“看得住的”多一样——量文字的长度。
///
/// 最坏步数是对着价目表用手算的，一共 348 步外加扫文字的 17624 粒：
///
/// - 头一句 `let … else`：10 步（同 `allow_line`）；`trim` 扫 63 + 4096 粒，`strip_prefix` 扫 63 + 4096 + 11 粒。
/// - 第二句：11 步；`split_once` 扫 63 + 4096 粒。
/// - 第三句：语句 1、调用 1、参数是一次 `trim`（调用 1、变量 1）、模式 2、else 里 3，**加上公理自己说的 300 步**，共 309 步；
///   `trim` 扫 63 + 4096 粒。
/// - `if`：语句 1、if 1、两个 `||` 2、三次比较各 3、里面那句 3，共 16 步。比的是公理交出来的文字：核对的一方不知道它是从哪里来的，
///   只知道最长 255 字节，三次各照这个数收——63 + 255 粒，再加上对面那段文字的 9、9、5 粒。
/// - 最后的 `Some(host)` 2 步。
#[test]
fn a_probe_whose_axiom_hands_back_text_says_so_too() {
    let text = std::fs::read_to_string(dir().join("probes").join("proxy_pass_line.wye")).unwrap();
    let (program, card, bounds) = check_source(&text, None).unwrap_or_else(|d| panic!("{}", d.msg));
    let steps = (348 * 64 + 4 * (63 + 4096) + 11 + 3 * (63 + 255) + 9 + 9 + 5u64).div_ceil(64);
    assert_eq!((steps, bounds.steps(), bounds.bytes(), bounds.budget_steps()), (624, 624, 0, 700));
    assert_eq!(measure(&program), Ok(Measured { steps, bytes: 0 }));
    let axiom = "url_host(url: Str max 4K) -> Option<Str> max 255，每次调用记 300 步";
    assert_eq!(card.axioms().iter().map(|a| a.line()).collect::<Vec<_>>(), [axiom]);
    let want = format!(
        "\
探针 proxy_pass_line

给它
  一段文字，最长 4 KB

还你
  Option<Str>（里面的文字是从给它的文字里切出来的、写在程序里的，或者下面那几个外面的函数交出来的）

信着的东西（没有核对：这几个函数是程序外面的代码；它们保证什么、一次花多少步，是程序里写的，没有谁查过）
  {axiom}

碰不了的东西
  探针自己什么都不碰：不看文件、端口、进程，不能写、不能联网、不能执行命令。上面那几个外面的函数做什么，这里管不了

上限（已核对：最坏情况也不会超过）
  步数：最坏 624 步，预算 700 步
  内存：不读文件
  一定终止：循环都有上界；不会除以零，算术不会溢出
  公理不在里面：它们的步数是照程序里写的数记的；外面的代码实际花多少、会不会停，这里核对不了
"
    );
    assert_eq!(wye_bounds::card(&card, &bounds), want);
    assert_eq!(wye_bounds::line(&card, &bounds), "探针，输入最长 4 KB，给出 Option<Str>；自己什么都不碰，信着 1 条公理（url_host）；最坏 624 步（预算 700）；不读文件；一定终止（公理照写的数记）");
    let listed = wye_bounds::trust(&program, &card, &bounds);
    assert!(listed.contains(&format!("    {axiom}\n  执行时看得住的：它交出来的值是不是说好的那种、在不在保证的范围里、里面的文字有没有比说好的长。不是的话，这一次调用没有结果\n")), "{listed}");
    // 公理说的最长多少改小一点，最坏步数跟着小：三次比较照的都是这个数。
    let shorter = text.replace("max 255", "max 63");
    assert_eq!(check_source(&shorter, None).unwrap().2.steps(), (348 * 64 + 4 * (63 + 4096) + 11 + 3 * (63 + 63) + 9 + 9 + 5u64).div_ceil(64));
}

/// 有函数调用自己的探针 `examples/probes/calc.wye`（S25）：卡片和清单说得出它凭什么会停、步数是怎么记的。
#[test]
fn a_probe_with_a_function_that_calls_itself_says_why_it_stops() {
    let text = std::fs::read_to_string(dir().join("probes").join("calc.wye")).unwrap();
    let (program, card, bounds) = check_source(&text, None).unwrap_or_else(|d| panic!("{}", d.msg));
    assert_eq!((bounds.steps(), bounds.bytes(), bounds.budget_steps(), program.proofs.len()), (11_958_808, 0, 12_000_000, 10));
    let full = wye_bounds::card(&card, &bounds);
    assert!(full.ends_with("\n上限（已核对：最坏情况也不会超过）\n  步数：最坏 11,958,808 步，预算 12,000,000 步\n  内存：不读文件\n  一定终止：循环都有上界，调用自己的函数最深几层、最多几遍都有上限；不会除以零，算术不会溢出，下标不会越界\n"), "{full}");
    let listed = wye_bounds::trust(&program, &card, &bounds);
    assert!(listed.contains("\n  调用自己的函数：每调用一次深度至少减 1、减不到下限以下，所以最深几层是定死的；最多进几遍是程序里写的数，用完了就交出写好的那个值\n"), "{listed}");
    assert!(listed.contains("\n    （这个步数里，调用自己的函数是照“最多几遍 × 走一遍最坏多少步”记的，通常比真的花的多得多）\n"), "{listed}");
    // 步数跟着写的遍数走：少一半遍数，差的正好是 128 遍函数体。
    let half = check_source(&text.replace("calls 256", "calls 128"), None).unwrap().2.steps();
    let quarter = check_source(&text.replace("calls 256", "calls 64"), None).unwrap().2.steps();
    assert!((bounds.steps() - half).abs_diff(2 * (half - quarter)) <= 2, "{half} {quarter}");
    // 没有这种函数的，卡片和清单上一个字也不提。
    for (name, text) in examples() {
        let (program, card, bounds) = check_source(&text, None).unwrap();
        assert!(!wye_bounds::card(&card, &bounds).contains("调用自己") && !wye_bounds::trust(&program, &card, &bounds).contains("调用自己"), "{name}");
    }
}

/// 往外面给的缓冲区里写字节的探针 `examples/probes/tokens.wye`（S26）：卡片说得出它往哪里写、写的是什么、最多多少，
/// 清单说得出哪一样是用它的程序自己的事。
#[test]
fn a_probe_that_writes_into_a_buffer_from_outside_says_so() {
    let text = std::fs::read_to_string(dir().join("probes").join("tokens.wye")).unwrap();
    let (program, card, bounds) = check_source(&text, None).unwrap_or_else(|d| panic!("{}", d.msg));
    // 一个 Byte 占 1 个字节：1M 个是 1,048,576；另外 19 个是写数的时候一位一位存着的那个缓冲区。
    assert_eq!((bounds.steps(), bounds.bytes(), program.proofs.len(), program.outs), (132_916_274, 1_048_576 + 19, 6, 1));
    let full = wye_bounds::card(&card, &bounds);
    assert!(full.starts_with("探针 tokens\n\n给它\n  一段文字，最长 64 KB\n\n还你\n  Result<Int, LexError>（里面的文字都是从给它的文字里切出来的，或者写在程序里的）\n  往你给的缓冲区 out 里写：Byte，最多 1,048,576 个（进来的时候先清空；没有结果的那一次，里面的东西不作数）\n\n碰不了的东西\n"), "{full}");
    assert!(full.contains("\n  内存：不读文件，数组最多占 1,048,595 字节，预算 2 MB\n"), "{full}");
    assert!(wye_bounds::line(&card, &bounds).starts_with("探针，输入最长 64 KB，给出 Result<Int, LexError>，往缓冲区 out 里写最多 1,048,576 个 Byte；什么都不碰；"));
    let listed = wye_bounds::trust(&program, &card, &bounds);
    assert!(listed.contains("\n    （外面给的、往里写的缓冲区也照最多几个成员记在这个账里）\n"), "{listed}");
    assert!(listed.contains("；没有结果的那一次，不去用缓冲区里的东西，也是它的事\n"), "{listed}");
    // 不往外写的探针，卡片和清单上一个字也不提。
    let text = std::fs::read_to_string(dir().join("probes").join("outline.wye")).unwrap();
    let (program, card, bounds) = check_source(&text, None).unwrap();
    assert!(!wye_bounds::card(&card, &bounds).contains("往你给的") && !wye_bounds::trust(&program, &card, &bounds).contains("外面给的"));
}

/// 数字每三位一个逗号，和卡片上印的一样。
fn group(n: u64) -> String {
    let digits = n.to_string();
    let mut out = String::new();
    for (i, c) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i) % 3 == 0 {
            out.push(',');
        }
        out.push(c);
    }
    out
}

/// `examples/fixes/` 里的三项修复。最坏步数是对着价目表用手算的：
///
/// - `account_files…`：第一句 `let … else`：语句 1、调用 1、路径 1、碰系统 64、模式 2、else 里 4（语句、return、调用、说明），共 73；
///   最后的 match：match 1、调用 1、路径 1、碰系统 64，三支的模式 3、2、2，最贵的一支是第一支：里面的 match 1、变量 1、
///   两支的模式 2、1、贵的那一支 5（done、with、两个变量、说明），共 10。73 + 67 + 7 + 10 = 157。
/// - `crontab…`：第一句 `let`：语句 1、match 1、调用 1、路径 1、碰系统 64、三支的模式各 2、最贵的一支 3（return、调用、说明）、`let` 的模式 1，共 78；
///   `if`：语句 1、if 1、条件 5 个节点、里面那句 4，共 11；最后的 match：67、模式 3、2、2、最贵的一支 3（调用、回执、说明），共 77。78 + 11 + 77 = 166。
/// - `pkexec…`：和 `crontab…` 一个样子，166。
#[test]
fn the_fixes_have_a_worst_case_and_this_card() {
    let policy = sample_policy();
    let read = |name: &str| std::fs::read_to_string(dir().join("fixes").join(name)).unwrap();
    for (name, steps, budget) in [("account_files_world_writable.wye", 157, 300), ("crontab_world_writable.wye", 166, 200), ("pkexec_setuid.wye", 166, 200)] {
        let (program, _, bounds) = check_source(&read(name), Some(&policy)).unwrap_or_else(|d| panic!("{name}: {}", d.msg));
        assert!(program.is_fix() && program.proofs.is_empty(), "{name}");
        assert_eq!((bounds.steps(), bounds.bytes(), bounds.budget_steps(), bounds.budget_bytes()), (steps, 0, budget, None), "{name}");
        assert_eq!(measure(&program), Ok(Measured { steps, bytes: 0 }), "{name}");
    }
    assert_eq!(std::fs::read_dir(dir().join("fixes")).unwrap().count(), 3);
    let (_, card, bounds) = check_source(&read("crontab_world_writable.wye"), None).unwrap();
    let want = "\
修复 crontab_world_writable

会改的东西（已核对：程序能做的动作就是这些，每一样最多做一次）
  去掉“其他用户可写”：/etc/crontab

能看的东西（已核对：程序用到的就是这些，不多不少）
  看属性：/etc/crontab

做不了的事
  别的文件一律不看、不改；不能改内容、不能删东西、不能放宽权限、不能联网、不能执行命令

改动怎么交代（已核对：动作交出的每份回执，在每条路上恰好交代一次）
  给出“改了”“没改成，改回去了”的时候手里一定有回执，这一次拿到的回执都在里面；给出“不用改”“没改成”的时候一份回执都没有拿到过

怎么撤回（执行它的程序守的规矩，不是这里核对的）
  真的改了才交出回执，动手之前记下原样。给出“改了”，这一次的改动都留下，各交出一份撤回的凭据；给出别的结论、中途停下，已经做的都照原样改回去

会给出的结论（已核对：只有这 5 种；读到的内容不会出现在结论里）
  改了：/etc/crontab 不再让其他用户写
  不用改：没有 /etc/crontab
  不用改：/etc/crontab 本来就不让其他用户写
  没改成：看不了 /etc/crontab 的权限
  没改成：改不了 /etc/crontab 的权限

上限（已核对：最坏情况也不会超过）
  步数：最坏 166 步，预算 200 步
  内存：不读文件
  一定终止：循环都有上界；不会除以零，算术不会溢出
";
    assert_eq!(wye_bounds::card(&card, &bounds), want);
    assert_eq!(wye_bounds::line(&card, &bounds), "修复；会去掉 /etc/crontab 的“其他用户可写”；看属性 /etc/crontab；5 种结论；最坏 166 步（预算 200）；不读文件；一定终止");
    // 第二种动作的卡片上说的是另一句话；两处改动的那一项有“改回去了”这种结论，排在最后。
    let (_, card, bounds) = check_source(&read("pkexec_setuid.wye"), None).unwrap();
    assert!(wye_bounds::card(&card, &bounds).contains("会改的东西（已核对：程序能做的动作就是这些，每一样最多做一次）\n  去掉 SUID、SGID 位：/usr/bin/pkexec\n"));
    assert_eq!(wye_bounds::line(&card, &bounds), "修复；会去掉 /usr/bin/pkexec 的 SUID、SGID 位；看属性 /usr/bin/pkexec；5 种结论；最坏 166 步（预算 200）；不读文件；一定终止");
    let (_, card, bounds) = check_source(&read("account_files_world_writable.wye"), None).unwrap();
    assert!(wye_bounds::card(&card, &bounds).contains(
        "会给出的结论（已核对：只有这 7 种；读到的内容不会出现在结论里）\n  改了：/etc/passwd 和 /etc/group 不再让其他用户写\n  改了：/etc/group 不再让其他用户写\n  改了：/etc/passwd 不再让其他用户写\n  不用改：/etc/passwd 和 /etc/group 本来就不让其他用户写\n  没改成：改不了 /etc/passwd 的权限\n  没改成：改不了 /etc/group 的权限\n  没改成，改回去了：改不了 /etc/group 的权限，/etc/passwd 的改动改回去了\n"
    ));
    // 政策不让改的，四层都过了也不行。能收紧权限的地方，不等于能去掉 SUID、SGID 位。
    let elsewhere = read("crontab_world_writable.wye").replace("/etc/crontab", "/boot/crontab");
    assert!(check_source(&elsewhere, None).is_ok());
    assert!(check_source(&elsewhere, Some(&policy)).unwrap_err().msg.contains("不允许"));
    let elsewhere = read("pkexec_setuid.wye").replace("/usr/bin/pkexec", "/etc/pkexec");
    assert!(check_source(&elsewhere, None).is_ok());
    assert!(check_source(&elsewhere, Some(&policy)).unwrap_err().msg.contains("示例的政策不允许去掉 \"/etc/pkexec\" 的 SUID、SGID 位"));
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
