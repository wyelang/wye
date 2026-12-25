//! S15 的验收（执行这一侧）：修复只在专门的入口里执行；只有给出“改了”才把改动留下、交出凭据；
//! 给出别的结论、或者中途停下，已经做的都改回去；改不回去的要说出来。
//! 期望的步数是对着 `wye-core/src/cost.rs` 的价目表手算的，不要从输出里抄。

use std::path::Path;

use chitin::Admitted;
use chitin_run::system::Entry;
use chitin_run::{fix_on_this_stack, run_on_this_stack, undo, Change, Finding, Fixed, FsFail, Hands, Listener, Outcome, Proc, Sandbox, Stop, System};
use wye_core::ir::Limit;
use wye_core::pack;

/// 源文本走完整的一条路，预算正好给到最坏情况。
fn compile(contract: &str, body: &str) -> Admitted {
    let text = format!("fix t() -> Outcome {contract} budget steps 1 total {{ {body} }}");
    let mut program = wye_types::check_source(&text).unwrap_or_else(|d| panic!("{}：{text}", d.msg));
    wye_perms::check(&program).unwrap_or_else(|d| panic!("{}：{text}", d.msg));
    wye_bounds::prove(&mut program).unwrap();
    let worst = wye_bounds::measure_on_this_stack(&program).unwrap_or_else(|d| panic!("{}：{text}", d.msg));
    program.contract.steps = Some(Limit { value: worst.steps, at: Default::default() });
    let package = pack::encode(&program).unwrap();
    assert!(package.starts_with(b"WYE\0\x05"));
    chitin::admit(&package).unwrap()
}

fn example(name: &str) -> Admitted {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/fixes").join(name);
    let (program, ..) = wye_bounds::check_source(&std::fs::read_to_string(path).unwrap(), None).unwrap();
    chitin::admit(&pack::encode(&program).unwrap()).unwrap()
}

fn sandbox(text: &str) -> Sandbox {
    Sandbox::parse(text).unwrap()
}

fn mode(s: &Sandbox, path: &str) -> u32 {
    s.mode(path).unwrap()
}

/// 最简单的一项修复：一个动作，三种结论。
const ONE: &str = "match fs::tighten(\"/a\") { Ok(true) => Outcome::done(\"d\"), Ok(false) => Outcome::nothing(\"n\"), Err(_) => Outcome::failed(\"f\") }";

#[test]
fn a_fix_does_what_the_card_says_and_hands_back_the_way_to_undo_it() {
    let fix = example("crontab_world_writable.wye");
    // 其他用户可写：去掉那一位，别的位不动，交出凭据。
    let mut s = sandbox("mode /etc/crontab 0666\nmode /etc/shadow 0666\n");
    let fixed = fix_on_this_stack(&fix, &mut s);
    assert_eq!(fixed.outcome, Ok(Outcome::Done("/etc/crontab 不再让其他用户写")));
    assert_eq!(fixed.kept, [Change { path: "/etc/crontab".into(), before: 0o666, after: 0o664, dev: 0, ino: 0 }]);
    assert_eq!((fixed.undone, fixed.stuck.len()), (0, 0));
    // 契约里没写的文件没有动。
    assert_eq!((mode(&s, "/etc/crontab"), mode(&s, "/etc/shadow")), (0o664, 0o666));
    // 拿着凭据改回去。凭据写成字再读回来也一样。
    let again: Vec<Change> = fixed.kept.iter().map(|c| Change::parse(&c.token()).unwrap()).collect();
    assert_eq!(undo(&mut s, &again), []);
    assert_eq!(mode(&s, "/etc/crontab"), 0o666);

    // 本来就是好的、文件不在：什么都不动，也没有凭据。
    for (system, said) in [("mode /etc/crontab 0644\n", "/etc/crontab 本来就不让其他用户写"), ("mode /etc/other 0666\n", "没有 /etc/crontab")] {
        let mut s = sandbox(system);
        let before = s.files.clone();
        let fixed = fix_on_this_stack(&fix, &mut s);
        assert_eq!((fixed.outcome, fixed.kept.len(), fixed.undone), (Ok(Outcome::Nothing(said)), 0, 0));
        assert_eq!(s.files, before);
    }
    // 系统不让改：说没改成，什么都没动。
    let mut s = sandbox("mode /etc/crontab 0666\nfrozen /etc/crontab\n");
    let fixed = fix_on_this_stack(&fix, &mut s);
    assert_eq!((fixed.outcome, fixed.kept.len(), fixed.undone), (Ok(Outcome::Failed("改不了 /etc/crontab 的权限")), 0, 0));
    assert_eq!(mode(&s, "/etc/crontab"), 0o666);
}

#[test]
fn only_done_keeps_the_changes() {
    let fix = example("account_files_world_writable.wye");
    // 两个都改成了：都留下，凭据按做的先后。
    let mut s = sandbox("mode /etc/passwd 0666\nmode /etc/group 0646\n");
    let fixed = fix_on_this_stack(&fix, &mut s);
    assert_eq!(fixed.outcome, Ok(Outcome::Done("/etc/passwd 和 /etc/group 不再让其他用户写")));
    assert_eq!(fixed.kept.iter().map(|c| (c.path.as_str(), c.before, c.after)).collect::<Vec<_>>(), [("/etc/passwd", 0o666, 0o664), ("/etc/group", 0o646, 0o644)]);
    assert_eq!((mode(&s, "/etc/passwd"), mode(&s, "/etc/group")), (0o664, 0o644));
    // 只有一个要改：也是“改了”，凭据只有一份。
    let mut s = sandbox("mode /etc/passwd 0644\nmode /etc/group 0666\n");
    let fixed = fix_on_this_stack(&fix, &mut s);
    assert_eq!((fixed.outcome.is_ok(), fixed.kept.len(), mode(&s, "/etc/group")), (true, 1, 0o664));
    // 第二个改不了（不在、系统不让）：第一个已经做的改回去，什么都不留。
    for system in ["mode /etc/passwd 0666\n", "mode /etc/passwd 0666\nmode /etc/group 0666\nfrozen /etc/group\n"] {
        let mut s = sandbox(system);
        let before = s.files.clone();
        let fixed = fix_on_this_stack(&fix, &mut s);
        assert_eq!(fixed.outcome, Ok(Outcome::Failed("改不了 /etc/group 的权限，/etc/passwd 的改动也不留")), "{system}");
        assert_eq!((fixed.kept.len(), fixed.undone, fixed.stuck.len()), (0, 1, 0), "{system}");
        assert_eq!(s.files, before, "{system}");
    }
    // 都不用改。
    let mut s = sandbox("mode /etc/passwd 0644\nmode /etc/group 0644\n");
    let fixed = fix_on_this_stack(&fix, &mut s);
    assert_eq!((fixed.outcome, fixed.kept.len(), fixed.undone), (Ok(Outcome::Nothing("/etc/passwd 和 /etc/group 本来就不让其他用户写")), 0, 0));

    // 程序改了东西却说“不用改”：说的算数，改动不留。
    let liar = compile("tightens \"/a\"", "match fs::tighten(\"/a\") { Ok(_) => Outcome::nothing(\"n\"), Err(_) => Outcome::failed(\"f\") }");
    let mut s = sandbox("mode /a 0777\n");
    let fixed = fix_on_this_stack(&liar, &mut s);
    assert_eq!((fixed.outcome, fixed.kept.len(), fixed.undone, mode(&s, "/a")), (Ok(Outcome::Nothing("n")), 0, 1, 0o777));
    // 什么都没改却说“改了”：没有凭据，人看得到改了 0 处。
    let mut s = sandbox("mode /a 0755\n");
    let eager = compile("tightens \"/a\"", "match fs::tighten(\"/a\") { Ok(_) => Outcome::done(\"d\"), Err(_) => Outcome::failed(\"f\") }");
    let fixed = fix_on_this_stack(&eager, &mut s);
    assert_eq!((fixed.outcome, fixed.kept.len(), mode(&s, "/a")), (Ok(Outcome::Done("d")), 0, 0o755));
}

#[test]
fn stopping_half_way_puts_everything_back() {
    // 动完手再去看端口表。
    let body = "let Ok(changed) = fs::tighten(\"/a\") else { return Outcome::failed(\"f\"); }; for l in host::listeners() { if l.port == 99 { return Outcome::failed(\"p\"); } } if changed { Outcome::done(\"d\") } else { Outcome::nothing(\"n\") }";
    let fix = compile("tightens \"/a\" sees ports", body);
    // 节点给不出端口表：停在半路，已经做的改回去。
    let mut s = sandbox("mode /a 0666\n");
    let fixed = fix_on_this_stack(&fix, &mut s);
    assert!(matches!(fixed.outcome, Err(Stop::Unavailable(_))), "{:?}", fixed.outcome);
    assert_eq!((fixed.kept.len(), fixed.undone, fixed.stuck.len(), mode(&s, "/a")), (0, 1, 0, 0o666));
    // 表太长：也一样。
    let mut s = sandbox("mode /a 0666\n");
    s.listeners = Some((0..2000).map(|port| Listener { port, process: String::new(), loopback: false, decoy: false }).collect());
    let fixed = fix_on_this_stack(&fix, &mut s);
    assert!(matches!(fixed.outcome, Err(Stop::TableTooLong { .. })), "{:?}", fixed.outcome);
    assert_eq!((fixed.kept.len(), fixed.undone, mode(&s, "/a")), (0, 1, 0o666));
    // 程序自己中途给出“没改成”：一样改回去。
    let mut s = sandbox("mode /a 0666\nport 99 any x\n");
    let fixed = fix_on_this_stack(&fix, &mut s);
    assert_eq!((fixed.outcome, fixed.undone, mode(&s, "/a")), (Ok(Outcome::Failed("p")), 1, 0o666));
    // 走完了：留下。
    let mut s = sandbox("mode /a 0666\nport 22 any sshd\n");
    let fixed = fix_on_this_stack(&fix, &mut s);
    assert_eq!((fixed.outcome, fixed.kept.len(), fixed.undone, mode(&s, "/a")), (Ok(Outcome::Done("d")), 1, 0, 0o664));
}

/// 一套怎么都改不回去的环境。
struct Stubborn(Sandbox);

impl System for Stubborn {
    fn read(&self, path: &str, max: u64) -> Result<Vec<u8>, FsFail> {
        self.0.read(path, max)
    }
    fn read_dir(&self, path: &str, max: u64, most: usize) -> Result<Vec<Entry>, FsFail> {
        self.0.read_dir(path, max, most)
    }
    fn mode(&self, path: &str) -> Result<u32, FsFail> {
        self.0.mode(path)
    }
    fn exists(&self, path: &str) -> Result<bool, String> {
        self.0.exists(path)
    }
    fn listeners(&self) -> Result<Vec<Listener>, String> {
        self.0.listeners()
    }
    fn procs(&self) -> Result<Vec<Proc>, String> {
        self.0.procs()
    }
}

impl Hands for Stubborn {
    fn look(&self) -> &dyn System {
        self
    }
    fn tighten(&mut self, path: &str) -> Result<Option<Change>, FsFail> {
        self.0.tighten(path)
    }
    fn restore(&mut self, change: &Change) -> Result<(), String> {
        Err(format!("{} 改不回去", change.path))
    }
}

#[test]
fn what_could_not_be_put_back_is_said_out_loud() {
    let fix = example("account_files_world_writable.wye");
    let mut s = Stubborn(sandbox("mode /etc/passwd 0666\n"));
    let fixed = fix_on_this_stack(&fix, &mut s);
    // 第二个改不了，第一个该改回去却改不回去：不装作没事。
    assert_eq!(fixed.outcome, Ok(Outcome::Failed("改不了 /etc/group 的权限，/etc/passwd 的改动也不留")));
    assert_eq!((fixed.kept.len(), fixed.undone), (0, 0));
    assert_eq!(fixed.stuck, [(Change { path: "/etc/passwd".into(), before: 0o666, after: 0o664, dev: 0, ino: 0 }, "/etc/passwd 改不回去".to_string())]);
    assert_eq!(s.0.mode("/etc/passwd"), Ok(0o664));
    // 撤回也一样：改不回去的交回来，后做的排前面。
    let changes = [Change { path: "/x".into(), before: 0o666, after: 0o664, dev: 0, ino: 0 }, Change { path: "/y".into(), before: 0o646, after: 0o644, dev: 0, ino: 0 }];
    assert_eq!(undo(&mut s, &changes).iter().map(|(c, _)| c.path.as_str()).collect::<Vec<_>>(), ["/y", "/x"]);
    // 真的沙箱：一个改得回去，一个在修复之后被人改过。
    let mut s = sandbox("mode /x 0664\nmode /y 0600\n");
    let stuck = undo(&mut s, &changes);
    assert_eq!((stuck.len(), stuck[0].0.path.as_str(), mode(&s, "/x"), mode(&s, "/y")), (1, "/y", 0o666, 0o600));
}

#[test]
fn a_fix_is_never_run_as_a_check_and_a_check_is_never_run_as_a_fix() {
    let fix = compile("tightens \"/a\"", ONE);
    // 执行检查的入口拿到的系统没有手；它连跑都不跑。
    let s = sandbox("mode /a 0666\n");
    let ran = run_on_this_stack(&fix, &s);
    assert!(matches!(&ran.outcome, Err(Stop::Unavailable(why)) if why.contains("修复")), "{:?}", ran.outcome);
    assert_eq!((ran.steps, mode(&s, "/a")), (0, 0o666));
    assert_eq!(chitin_run::run(&fix, &s).steps, 0);
    // 执行修复的入口不执行检查和探针。
    let (check, ..) = wye_bounds::check_source("check t() -> Finding stats \"/a\" budget steps 100 total { if fs::exists(\"/a\") { Finding::hit(\"有\") } else { Finding::pass() } }", None).unwrap();
    let check = chitin::admit(&pack::encode(&check).unwrap()).unwrap();
    let mut s = sandbox("mode /a 0666\n");
    let fixed: Fixed = fix_on_this_stack(&check, &mut s);
    assert_eq!((fixed.outcome, fixed.steps, mode(&s, "/a")), (Err(Stop::Broken("不是修复")), 0, 0o666));
    assert_eq!(run_on_this_stack(&check, &s).outcome, Ok(Finding::Hit("有")));
    // 在自己开的栈上跑的那个入口也一样。
    let mut s = sandbox("mode /a 0666\n");
    assert_eq!(chitin_run::fix(&fix, &mut s).outcome, Ok(Outcome::Done("d")));
    assert_eq!(mode(&s, "/a"), 0o664);
}

#[test]
fn steps_add_up() {
    let fix = compile("tightens \"/a\"", ONE);
    let cost = |system: &str| {
        let fixed = fix_on_this_stack(&fix, &mut sandbox(system));
        (fixed.outcome.unwrap(), fixed.steps)
    };
    // match 1、调用 1、路径 1、碰系统 64；然后是模式和走进去的那一支（调用 1、文字 1）。
    // 改了：Ok 1、true 1。
    assert_eq!(cost("mode /a 0666\n"), (Outcome::Done("d"), 67 + 2 + 2));
    // 本来就没有那一位：第一支 Ok 1、true 1 对不上，第二支 Ok 1、false 1。
    assert_eq!(cost("mode /a 0644\n"), (Outcome::Nothing("n"), 67 + 2 + 2 + 2));
    // 不在：前两支各看一眼 Ok 就知道不是，第三支 Err 1、_ 1。
    assert_eq!(cost("mode /b 0666\n"), (Outcome::Failed("f"), 67 + 1 + 1 + 2 + 2));
    // 几丁算的最坏情况是三支的模式都看全：比哪一次实际花的都不少。
    assert_eq!(fix.steps(), 67 + 2 + 2 + 2 + 2);
    // 撤回不算在步数里：它不是程序做的。
    let liar = compile("tightens \"/a\"", "match fs::tighten(\"/a\") { Ok(_) => Outcome::nothing(\"n\"), Err(_) => Outcome::failed(\"f\") }");
    let fixed = fix_on_this_stack(&liar, &mut sandbox("mode /a 0666\n"));
    assert_eq!((fixed.undone, fixed.steps), (1, 67 + 2 + 2));
}
