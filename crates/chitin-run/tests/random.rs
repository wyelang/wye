//! 差分测试：随机造程序、随机造文件，看三方说的是不是一回事。
//!
//! - 前端放行的，几丁独立得出同样的结论：同样的最坏步数、同样的字节数；前端说有问题的，几丁也说有问题。
//! - 真的执行，实际花的步数和读进的字节数不超过算出来的上界；不会走到“不该出现的情况”。
//!
//! - 算不出来、要靠变量之间的关系的地方，前端找出理由挂在程序上，几丁照着核对。理由不是可信的：
//!   把它们随便改一改，两边还得说一样的话；改过以后两边都还放行的，照样跑，照样不许超。
//!
//! - 造出来的程序八个里有一个是修复（S15）：它在一套摆出来的环境里真的动手。只有给出“改了”才留下改动，
//!   留下的每一处都是契约里写的文件、只少了“其他用户可写”那一位，拿着凭据改得回去；给出别的结论，环境和动手之前一模一样。
//!
//! - 探针可以调用公理（S16）：程序外面的代码，检查的两边都只照它的契约来。外面的代码不守保证、交出来的不是说好的那种值、
//!   根本没有给，执行的一方都要看得出来，停下，不是拿着那个值接着算；花的步数照样不许超。
//!
//! 程序是照着语法造的源文本，走完整的一条路：解析、类型、权限、预算、打包、几丁、执行。
//! 想多跑一些：`WYE_RANDOM=200000 cargo test --release -p chitin-run --test random`。

use chitin::Layer;
use chitin::Admitted;
use chitin_run::{call_on_this_stack, call_with_on_this_stack, fix_on_this_stack, run_on_this_stack, undo, Datum, Finding, Listener, Outcome, Proc, Sandbox, Stop};
use wye_core::ir::{Block, Expr, ExprKind, Iter, Limit, Program, Proof, Stmt, What};
use wye_core::stdlib::Func;
use wye_core::ty::Ty;
use wye_core::pack;
use wye_core::rules::HELD;

mod gen;
use gen::{Gen, Rng, DIR, FILES, OWN};

/// 摆一套环境。文件专挑难对付的：全是换行、全是分隔符、不是 UTF-8、正好顶到上限。
fn sandbox(rng: &mut Rng) -> Sandbox {
    let mut out = Sandbox::default();
    for f in FILES {
        if rng.chance(15) {
            continue;
        }
        let len = [0, 1, 5, 63, 64, 65, 200, 1000, 1024, 2000][rng.below(10)];
        let kind = rng.below(8);
        let content: Vec<u8> = (0..len)
            .map(|_| match kind {
                0 => b'\n',
                1 => [b':', b' ', b',', b'a'][len % 4],
                2 => rng.below(256) as u8,
                3 => b"\n 0"[rng.below(3)],
                _ => b"\n\n  ::,,==aabxyz0123479-\r\tPermitRootLogin yes"[rng.below(45)],
            })
            .collect();
        out.files.insert(f.into(), (content, rng.below(0o10000) as u32));
    }
    // 目录：没有、空的、几个文件、正好 256 个、多一个；内容加起来有时超过 `max:`。
    let count = [0, 0, 1, 2, 3, 5, 9, 256, 256, 257][rng.below(10)];
    if rng.chance(80) {
        out.dirs.insert(DIR.into());
    }
    let most = [0, 1, 8, 16, 65, 300][rng.below(6)];
    for i in 0..count {
        let name = match rng.below(12) {
            0 => format!("sub{i}/x"),
            1 => format!("{i:03}{}", "n".repeat(252)),
            2 => format!(".{i}"),
            _ => format!("{i}.conf"),
        };
        let len = if rng.chance(50) { most } else { rng.below(most + 1) };
        let content = (0..len).map(|_| b"\n\n  ::,=ab019-\tyes\xff"[rng.below(19)]).collect();
        out.files.insert(format!("{DIR}{name}"), (content, 0o644));
    }
    let name = |rng: &mut Rng| ["sshd", "", "a", "nginx: worker", "一二三", "PermitRootLogin", &"长".repeat(40)][rng.below(7)].to_string();
    let ports = if rng.chance(20) { 1024 } else { rng.below(30) };
    out.listeners = Some((0..ports).map(|_| Listener { port: rng.below(65_536) as u16, process: name(rng), loopback: rng.chance(50), decoy: rng.chance(10) }).collect());
    let procs = if rng.chance(10) { 4096 } else { rng.below(50) };
    out.procs = Some((0..procs).map(|_| Proc { pid: rng.below(70_000) as u32, name: name(rng) }).collect());
    out
}

#[derive(Default, Debug)]
struct Tally {
    admitted: u32,
    /// 放行的里面，自己定义了函数的。
    with_functions: u32,
    /// 放行的里面，有函数带着契约的；被拒的里面有的。
    with_contracts: u32,
    refused_with_contracts: u32,
    refused: u32,
    discarded: u32,
    /// 放行的里面，带着理由的；契约里写了关系的；被拒的里面带着理由的（找到了一些，还是不够）。
    with_proofs: u32,
    with_relations: u32,
    refused_with_proofs: u32,
    refused_with_relations: u32,
    /// 放行的、被拒的里面，用了数组的；放行的里面，下标靠理由才过的。
    with_arrays: u32,
    refused_with_arrays: u32,
    with_index_proofs: u32,
    /// 放行的、被拒的里面，按字节看文字的；放行的里面，没有数组、取字节的下标靠理由才过的；放行的里面两个特性位都是 1 的。
    with_bytes: u32,
    refused_with_bytes: u32,
    with_types: u32,
    with_types_alone: u32,
    refused_with_types: u32,
    with_byte_proofs: u32,
    with_both_flags: u32,
    /// 把理由改坏：改了多少回；两边都还放行的（跑了）；两边都拒的。
    tampered: u32,
    tampered_still_fine: u32,
    tampered_refused: u32,
    /// 放行的里面，关系里算上了可变变量的；带着不变式的；有不变式靠理由过了赋值的；改坏的时候动的是不变式的。
    moving: u32,
    with_invariants: u32,
    with_kept: u32,
    tampered_invariants: u32,
    /// 上界太大、没有真的去跑的。
    too_long: u32,
    runs: u32,
    /// 走到各种结局的次数。
    pass: u32,
    hit: u32,
    skipped: u32,
    /// 实际步数正好等于上界的次数，和离上界最近的比例。
    exact: u32,
    closest: f64,
    /// 放行的里面是修复的；执行修复的次数；各种结局；留下了改动的、做了又改回去的。
    fixes: u32,
    fix_runs: u32,
    done: u32,
    nothing: u32,
    failed: u32,
    reverted: u32,
    kept: u32,
    undone: u32,
    /// 去掉 SUID、SGID 位的改动留下了几处；一次留下两处以上的有几次。
    demoted: u32,
    several: u32,
    /// 把回执的交代改坏了几回（两边都拒了）。
    unsettled: u32,
}

/// 跑完一次的样子：两种程序都能比。
#[derive(Debug, PartialEq)]
struct Went {
    outcome: Result<String, Stop>,
    steps: u64,
    bytes: u64,
}

/// 跑一遍。检查只看；修复在这套环境的一份抄本上动手，顺便核对它守不守规矩。
fn go(admitted: &Admitted, system: &Sandbox, rng: &mut Rng, tally: &mut Tally, shown: &dyn Fn() -> String) -> Went {
    if !admitted.program().is_fix() {
        let ran = run_on_this_stack(admitted, system);
        match &ran.outcome {
            Ok(Finding::Pass) => tally.pass += 1,
            Ok(Finding::Hit(_)) => tally.hit += 1,
            Ok(Finding::Skipped(_)) => tally.skipped += 1,
            Err(_) => {}
        }
        return Went { outcome: ran.outcome.map(|f| format!("{f:?}")), steps: ran.steps, bytes: ran.bytes };
    }
    // 执行检查的入口不执行它，也就碰不到这套环境。
    let ran = run_on_this_stack(admitted, system);
    assert!(matches!(ran.outcome, Err(Stop::Unavailable(_))) && ran.steps == 0, "{}", shown());
    let mut hands = system.clone();
    // 有的文件不让改权限。
    for f in FILES {
        if rng.chance(20) {
            hands.frozen.insert(f.into());
        }
    }
    let before = hands.files.clone();
    let fixed = fix_on_this_stack(admitted, &mut hands);
    tally.fix_runs += 1;
    assert!(fixed.stuck.is_empty(), "改不回去：{:?}\n{}", fixed.stuck, shown());
    let contract = &admitted.program().contract;
    if let Ok(Outcome::Done(_)) = fixed.outcome {
        tally.done += 1;
        // 说“改了”，就真的有改动留下：这句话是拿着回执才说得出来的。
        assert!(!fixed.kept.is_empty(), "说改了，却什么都没留下\n{}", shown());
        tally.kept += 1;
        tally.several += u32::from(fixed.kept.len() > 1);
        assert_eq!(fixed.undone, 0, "{}", shown());
        // 留下的每一处：契约里写的文件、写的那一种动作，各最多一处，只少了那几位。
        let mut expect = before.clone();
        for (n, change) in fixed.kept.iter().enumerate() {
            let allowed = if change.act == chitin_run::Act::Demote { &contract.demotes } else { &contract.tightens };
            tally.demoted += u32::from(change.act == chitin_run::Act::Demote);
            assert!(allowed.iter().any(|g| g.path == change.path) && !hands.frozen.contains(&change.path), "{change:?}\n{}", shown());
            assert!(fixed.kept[..n].iter().all(|c| c.path != change.path), "同一个文件改了两回\n{}", shown());
            assert!(change.before & change.act.bits() != 0 && change.after == change.before & !change.act.bits(), "{change:?}\n{}", shown());
            let file = expect.get_mut(&change.path).unwrap();
            assert_eq!(file.1, change.before, "{}", shown());
            file.1 = change.after;
        }
        // 别的什么都没动：内容一个字节不差，别的文件的权限位也不差。
        assert_eq!(hands.files, expect, "{}", shown());
        // 拿着凭据改得回去；凭据写成字再读回来也一样。
        let tokens: Vec<_> = fixed.kept.iter().map(|c| chitin_run::Change::parse(&c.token()).unwrap()).collect();
        assert_eq!(tokens, fixed.kept);
        assert!(undo(&mut hands, &tokens).is_empty(), "{}", shown());
    } else {
        match &fixed.outcome {
            // 说“不用改”“没改成”，就真的一处都没动过：手里有回执的时候说不出这两句话。
            Ok(Outcome::Nothing(_)) => {
                tally.nothing += 1;
                assert_eq!(fixed.undone, 0, "说不用改，却动过手\n{}", shown());
            }
            Ok(Outcome::Failed(_)) => {
                tally.failed += 1;
                assert_eq!(fixed.undone, 0, "说没改成，却动过手\n{}", shown());
            }
            // 说“改回去了”，就真的动过手、也真的改回去了。
            Ok(Outcome::Reverted(_)) => {
                tally.reverted += 1;
                assert!(fixed.undone > 0, "说改回去了，却没有动过手\n{}", shown());
            }
            _ => {}
        }
        tally.undone += u32::from(fixed.undone > 0);
        assert!(fixed.kept.is_empty(), "{}", shown());
    }
    // 没有给出“改了”的、改回去以后的：和动手之前一模一样。
    assert_eq!(hands.files, before, "{}", shown());
    Went { outcome: fixed.outcome.map(|o| format!("{o:?}")), steps: fixed.steps, bytes: fixed.bytes }
}

/// 上界超过这么多步的不跑：没开优化时一秒大约只有几千万步。
const MOST_STEPS: u64 = if cfg!(debug_assertions) { 3_000_000 } else { 200_000_000 };

/// 把程序带着的不变式随便改一处：说得松一点、紧一点、挂到别处、换个理由。
fn spoil(program: &mut Program, rng: &mut Rng) {
    let held = &mut program.invariants;
    let i = rng.below(held.len());
    if held[i].terms.is_empty() {
        held.remove(i);
        return;
    }
    let bump = |n: i64, rng: &mut Rng| [n.wrapping_add(1), n.wrapping_sub(1), n.wrapping_neg(), 0, i64::MIN, i64::MAX][rng.below(6)];
    match rng.below(14) {
        0 => _ = held.remove(i),
        1 | 2 => held[i].constant = bump(held[i].constant, rng),
        3 | 4 => {
            let j = rng.below(held[i].terms.len());
            held[i].terms[j].1 = bump(held[i].terms[j].1, rng)
        }
        5 => {
            let j = rng.below(held[i].terms.len());
            let id = &mut held[i].terms[j].0;
            *id = if rng.chance(50) { id.wrapping_add(1) } else { id.saturating_sub(1) }
        }
        6 => {
            let j = rng.below(held[i].terms.len());
            held[i].terms.remove(j);
        }
        7 => held[i].mu = [0, 2, 3, u64::MAX][rng.below(4)],
        // 两边同乘一个数：说的是同一回事。
        8 => {
            held[i].mu = held[i].mu.saturating_mul(2);
            held[i].by.iter_mut().for_each(|t| t.1 = t.1.saturating_mul(2));
        }
        9 => held[i].by.clear(),
        10 if !held[i].by.is_empty() => {
            let j = rng.below(held[i].by.len());
            let t = &mut held[i].by[j];
            match rng.below(5) {
                0 => t.1 = t.1.wrapping_add(1),
                1 => t.0 = t.0.wrapping_add(1),
                2 => t.0 = t.0.saturating_sub(1),
                3 => t.0 ^= HELD,
                _ => t.1 = 0,
            }
        }
        11 => held[i].node = if rng.chance(50) { held[i].node.wrapping_add(1) } else { held[i].node.saturating_sub(1) },
        // 再带一条差不多的。
        12 => {
            let mut extra = held[i].clone();
            extra.constant = extra.constant.saturating_add(1 + rng.below(3) as i64);
            held.insert(if rng.chance(90) { i + 1 } else { i }, extra);
        }
        _ => {
            let j = rng.below(held.len());
            held.swap(i, j)
        }
    }
}

/// 把程序带着的理由随便改一处。改出来的多半不成立，有的连样子都不对。
fn tamper(program: &mut Program, rng: &mut Rng) {
    // 带着不变式的，一半的时候改不变式；偶尔把“关系里算不算可变的变量”拨到另一边。
    if !program.invariants.is_empty() && rng.chance(50) {
        return spoil(program, rng);
    }
    if rng.chance(3) {
        program.moving = !program.moving;
        return;
    }
    let proofs = &mut program.proofs;
    let i = rng.below(proofs.len());
    let what = |rng: &mut Rng| [What::Upper, What::Lower, What::Span, What::Requires(rng.below(3) as u32), What::Ensures(rng.below(3) as u32), What::Index, What::Kept(rng.below(3) as u32), What::Room, What::Place][rng.below(9)];
    match rng.below(14) {
        0 | 1 => _ = proofs.remove(i),
        2 => proofs[i].mu = [0, 1, 2, 3, u64::MAX][rng.below(5)],
        // 两边同乘一个数：说的是同一回事。
        3 => {
            let by = [2, 3, 1 << 40][rng.below(3)];
            proofs[i].mu = proofs[i].mu.saturating_mul(by);
            proofs[i].terms.iter_mut().for_each(|t| t.1 = t.1.saturating_mul(by));
        }
        4 | 5 if !proofs[i].terms.is_empty() => {
            let j = rng.below(proofs[i].terms.len());
            let t = &mut proofs[i].terms[j];
            match rng.below(6) {
                0 => t.1 = t.1.wrapping_add(1),
                1 => t.1 = t.1.wrapping_sub(1),
                2 => t.1 = u64::MAX,
                3 => t.0 = t.0.wrapping_add(1),
                4 => t.0 = t.0.saturating_sub(1),
                _ => _ = proofs[i].terms.remove(j),
            }
        }
        6 => proofs[i].terms.push((rng.below(12) as u32, 1 + rng.below(3) as u64)),
        7 => proofs[i].terms.insert(0, (rng.below(4) as u32, 1)),
        8 => proofs[i].terms.clear(),
        9 => proofs[i].what = what(rng),
        10 => proofs[i].node = if rng.chance(50) { proofs[i].node.wrapping_add(1) } else { proofs[i].node.saturating_sub(1) },
        // 往别处再挂一条。
        11 | 12 => {
            let mut extra: Proof = proofs[i].clone();
            extra.node = if rng.chance(30) { u32::MAX } else { rng.below(extra.node as usize * 2 + 8) as u32 };
            extra.what = what(rng);
            let at = proofs.iter().position(|p| (p.node, p.what) >= (extra.node, extra.what)).unwrap_or(proofs.len());
            proofs.insert(if rng.chance(90) { at } else { 0 }, extra);
        }
        _ => {
            let j = rng.below(proofs.len());
            proofs.swap(i, j)
        }
    }
}

/// 理由被改过的程序：前端和几丁各自核对，说的得是一回事；两边都还放行的，跑一遍，不许超、不许走到不该出现的情况。
fn tampered(program: &Program, seed: u64, tally: &mut Tally, text: &str) {
    let mut rng = Rng(seed.wrapping_mul(0xd6e8_feb8_6659_fd93) | 1);
    let at = Default::default();
    for _ in 0..4 {
        let mut changed = program.clone();
        (0..1 + rng.below(2)).for_each(|_| {
            if !changed.proofs.is_empty() {
                tamper(&mut changed, &mut rng)
            }
        });
        if changed.proofs == program.proofs && changed.invariants == program.invariants && changed.moving == program.moving {
            continue;
        }
        tally.tampered += 1;
        tally.tampered_invariants += u32::from(changed.invariants != program.invariants);
        changed.contract.steps = Some(Limit { value: u64::MAX, at });
        changed.contract.bytes = Some(Limit { value: u64::MAX, at });
        let shown = || format!("{text}
原来的理由：{:?}
{:?}
改成了：{:?}
{:?}
算上可变的变量：{}", program.proofs, program.invariants, changed.proofs, changed.invariants, changed.moving);
        let front = wye_bounds::measure_on_this_stack(&changed);
        let back = chitin::check_on_this_stack(changed.clone());
        let (worst, admitted) = match (front, back) {
            (Ok(worst), Ok(admitted)) => (worst, admitted),
            (Err(_), Err(refusal)) => {
                assert_eq!(refusal.layer, Layer::Bounds, "{refusal}
{}", shown());
                tally.tampered_refused += 1;
                continue;
            }
            (Ok(worst), Err(refusal)) => panic!("理由改过以后，前端放行（{} 步），几丁拒了：{refusal}
{}", worst.steps, shown()),
            (Err(d), Ok(admitted)) => panic!("理由改过以后，前端拒了（{}），几丁放行（{} 步）
{}", d.msg, admitted.steps(), shown()),
        };
        assert_eq!((admitted.steps(), admitted.bytes()), (worst.steps, worst.bytes), "{}", shown());
        tally.tampered_still_fine += 1;
        if worst.steps > MOST_STEPS {
            continue;
        }
        changed.contract.steps = Some(Limit { value: worst.steps, at });
        changed.contract.bytes = Some(Limit { value: worst.bytes, at });
        let admitted = chitin::check_on_this_stack(changed.clone()).unwrap();
        let system = sandbox(&mut rng);
        let ran = go(&admitted, &system, &mut rng, tally, &shown);
        assert!(ran.outcome.is_ok(), "理由改过以后还放行，跑起来却停了：{:?}，花了 {} 步，上界 {}
{}
{system:?}", ran.outcome, ran.steps, worst.steps, shown());
        assert!(ran.steps <= worst.steps && ran.bytes <= worst.bytes, "{}", shown());
    }
}

/// 走遍程序体里的每个表达式，可以改。
fn each_expr(b: &mut Block, f: &mut dyn FnMut(&mut Expr)) {
    fn expr(e: &mut Expr, f: &mut dyn FnMut(&mut Expr)) {
        f(e);
        match &mut e.kind {
            ExprKind::Call(_, items) | ExprKind::Invoke(_, items) | ExprKind::Make(_, items) | ExprKind::Tuple(items) | ExprKind::Array(items) => items.iter_mut().for_each(|i| expr(i, f)),
            ExprKind::Field(inner, _) | ExprKind::Unary(_, inner) | ExprKind::Return(inner) | ExprKind::Index(_, inner) => expr(inner, f),
            ExprKind::Binary(_, a, b) => {
                expr(a, f);
                expr(b, f);
            }
            ExprKind::Block(b) => each_expr(b, f),
            ExprKind::If(cond, then, other) => {
                expr(cond, f);
                each_expr(then, f);
                other.iter_mut().for_each(|e| expr(e, f));
            }
            ExprKind::Match(subject, arms) => {
                expr(subject, f);
                for arm in arms {
                    arm.guard.iter_mut().for_each(|g| expr(g, f));
                    expr(&mut arm.body, f);
                }
            }
            ExprKind::Int(_) | ExprKind::Str(_) | ExprKind::Bool(_) | ExprKind::Local(_) | ExprKind::Lend(_) | ExprKind::Break | ExprKind::Continue => {}
        }
    }
    for s in &mut b.stmts {
        match s {
            Stmt::Let { init, else_, .. } => {
                expr(init, f);
                else_.iter_mut().for_each(|b| each_expr(b, f));
            }
            Stmt::For { iter, body, .. } => {
                match iter {
                    Iter::Range(lo, hi) => {
                        expr(lo, f);
                        expr(hi, f);
                    }
                    Iter::Each(e) => expr(e, f),
                }
                each_expr(body, f);
            }
            Stmt::Assign { value, .. } | Stmt::Push { value, .. } => expr(value, f),
            Stmt::Put { index, value, .. } => {
                expr(index, f);
                expr(value, f);
            }
            Stmt::Expr(e) => expr(e, f),
        }
    }
    b.tail.iter_mut().for_each(|e| expr(e, f));
}

/// 把一项放行了的修复里回执的交代改坏一处：改了却说不用改、说没改成；同一份回执交代两次；两份并成一份的地方少并一份。
/// 类型都还对得上，坏的只有“恰好交代一次”。前端的那一份和几丁的那一份都要拒——这条规矩两边各写了一遍。
fn unsettled(program: &Program, seed: u64, tally: &mut Tally, text: &str) {
    let mut rng = Rng(seed.wrapping_mul(0x2545_f491_4f6c_dd1d) | 1);
    let at = Default::default();
    let spans = vec![Default::default(); program.locals.len()];
    assert!(wye_types::once::check(&program.body, &program.locals, &spans).is_ok(), "{text}");
    // 有几处可以改。
    let count = |p: &Program| {
        let (mut says, mut joins) = (0, 0);
        each_expr(&mut p.body.clone(), &mut |e| match &e.kind {
            ExprKind::Call(Func::OutcomeDone | Func::OutcomeReverted, _) => says += 1,
            ExprKind::Call(Func::ChangeWith, _) => joins += 1,
            _ => {}
        });
        (says, joins)
    };
    let (says, joins) = count(program);
    for _ in 0..3 {
        let kind = rng.below(if joins > 0 { 4 } else { 3 });
        let target = rng.below(if kind == 3 { joins } else { says }.max(1));
        let (mut changed, mut seen, mut hit) = (program.clone(), 0, false);
        each_expr(&mut changed.body, &mut |e| {
            let here = match (&e.kind, kind) {
                (ExprKind::Call(Func::OutcomeDone | Func::OutcomeReverted, _), 0..=2) | (ExprKind::Call(Func::ChangeWith, _), 3) => {
                    seen += 1;
                    seen - 1 == target && !hit
                }
                _ => false,
            };
            if !here {
                return;
            }
            hit = true;
            let ExprKind::Call(f, args) = &mut e.kind else { unreachable!() };
            match kind {
                // 改了却说不用改、说没改成。
                0 | 1 => {
                    *f = if kind == 0 { Func::OutcomeNothing } else { Func::OutcomeFailed };
                    args.remove(0);
                }
                // 同一份回执交代两次。
                2 => args[0] = Expr { ty: Ty::Change, at, kind: ExprKind::Call(Func::ChangeWith, vec![args[0].clone(), args[0].clone()]) },
                // 少并一份。
                _ => {
                    let kept = args.remove(rng.below(2));
                    *e = kept;
                }
            }
        });
        if !hit {
            continue;
        }
        tally.unsettled += 1;
        assert!(wye_types::once::check(&changed.body, &changed.locals, &spans).is_err(), "回执的交代改坏了，前端没有拦住（第 {kind} 种，第 {target} 处）\n{text}");
        let refusal = chitin::check_on_this_stack(changed).expect_err(text);
        assert_eq!(refusal.layer, Layer::Types, "{refusal}\n{text}");
    }
}

fn round(seed: u64, tally: &mut Tally) {
    let text = Gen::program(seed);
    let mut program = match wye_types::check_source(&text) {
        Ok(program) => program,
        // 两边都离开的 if 后面还有话：前端不许，跳过这一个。
        Err(d) if d.msg.contains("永远走不到") => {
            tally.discarded += 1;
            return;
        }
        Err(d) => panic!("造出来的程序类型就不对（{}）：\n{text}", d.msg),
    };
    wye_perms::check_on_this_stack(&program).unwrap_or_else(|d| panic!("造出来的程序权限就不对（{}）：\n{text}", d.msg));

    let at = Default::default();
    let contracted = program.funcs.iter().any(|f| f.contract.is_some());
    let related = program.funcs.iter().any(|f| f.contract.as_ref().is_some_and(|c| c.relational()));
    let arrays = program.uses_arrays();
    let bytes = program.uses_bytes();
    let types = program.uses_types();
    // 只看范围算不出来的地方，找一找有没有别的理由。找到的挂在程序上，后面两边都照着它核对。
    wye_bounds::prove_on_this_stack(&mut program);
    let proved = !program.proofs.is_empty();
    let measured = wye_bounds::measure_on_this_stack(&program);
    let Ok(worst) = measured else {
        // 前端说可能溢出、圈数没有上界：不管预算给多少，几丁也得拒。
        program.contract.steps = Some(Limit { value: u64::MAX, at });
        program.contract.bytes = Some(Limit { value: u64::MAX, at });
        let refusal = chitin::check_on_this_stack(program).expect_err(&text);
        assert_eq!(refusal.layer, Layer::Bounds, "{refusal}\n{text}");
        tally.refused += 1;
        tally.refused_with_contracts += u32::from(contracted);
        tally.refused_with_proofs += u32::from(proved);
        tally.refused_with_relations += u32::from(related);
        tally.refused_with_arrays += u32::from(arrays);
        tally.refused_with_bytes += u32::from(bytes);
        tally.refused_with_types += u32::from(types);
        return;
    };
    program.contract.steps = Some(Limit { value: worst.steps, at });
    program.contract.bytes = Some(Limit { value: worst.bytes, at });
    wye_bounds::check_on_this_stack(&program).unwrap();

    let package = pack::encode(&program).unwrap();
    let admitted = chitin::admit_on_this_stack(&package).unwrap_or_else(|e| panic!("前端放行了，几丁没有：{e}\n{text}"));
    assert_eq!((admitted.steps(), admitted.bytes()), (worst.steps, worst.bytes), "{text}");
    assert_eq!(admitted.program().proofs, program.proofs, "{text}");
    assert_eq!((admitted.program().moving, &admitted.program().invariants), (program.moving, &program.invariants), "{text}");
    program.contract.steps = Some(Limit { value: worst.steps - 1, at });
    assert!(chitin::check_on_this_stack(program.clone()).is_err(), "{text}");
    tally.admitted += 1;
    tally.with_proofs += u32::from(!program.proofs.is_empty());
    tally.with_relations += u32::from(related);
    tally.with_arrays += u32::from(arrays);
    tally.with_index_proofs += u32::from(program.proofs.iter().any(|p| p.what == What::Index));
    tally.with_bytes += u32::from(bytes);
    tally.with_types += u32::from(types);
    tally.with_types_alone += u32::from(types && !bytes && !program.moving);
    tally.with_byte_proofs += u32::from(bytes && !arrays && program.proofs.iter().any(|p| p.what == What::Index));
    tally.with_both_flags += u32::from(bytes && program.moving);
    // 关系里算上了可变变量的是版本 7（修复是 8）。不算的里面：修复是版本 6 的包；别的里面，用了数组的是版本 4，没用的还是原来的版本。
    let fix = program.is_fix();
    assert_eq!(text.starts_with("fix ") || text.contains(" fix t()"), fix, "{text}");
    // 按字节看文字的、自己定义了类型的是版本 9（修复是 10）：版本号后面跟着特性位，算没算上可变变量也在那里面。
    let version = package.get(4).copied();
    assert_eq!(version >= Some(9), bytes || types, "{text}");
    assert_eq!(types, OWN.iter().any(|(name, _)| text.contains(name)), "{text}");
    if bytes || types {
        assert_eq!((version, package[5]), (Some(if fix { 10 } else { 9 }), u8::from(program.moving) | (2 * u8::from(bytes)) | (4 * u8::from(types))), "{text}");
    } else {
        assert_eq!(version >= Some(7), program.moving, "{text}");
        assert_eq!(version == Some(6) || version == Some(8), fix, "{text}");
        assert!(fix || program.moving || (version == Some(4)) == arrays, "{text}");
    }
    // 算上可变变量，是因为不算过不了：总带着理由。不变式只有这样的程序才有。
    assert!(!program.moving || !program.proofs.is_empty(), "{text}");
    assert!(program.moving || program.invariants.is_empty(), "{text}");
    tally.moving += u32::from(program.moving);
    tally.with_invariants += u32::from(!program.invariants.is_empty());
    tally.with_kept += u32::from(program.proofs.iter().any(|p| matches!(p.what, What::Kept(_))));
    assert!(admitted.program().is_fix() == fix && admitted.program().contract.acts().count() == program.contract.acts().count(), "{text}");
    tally.fixes += u32::from(fix);
    if fix {
        unsettled(&program, seed, tally, &text);
    }
    if !program.proofs.is_empty() {
        tampered(&program, seed, tally, &text);
    }
    tally.with_functions += u32::from(!admitted.program().funcs.is_empty());
    tally.with_contracts += u32::from(contracted);
    assert_eq!(admitted.program().funcs.iter().any(|f| f.contract.is_some()), contracted, "{text}");

    // 预算正好给到上界。实际执行要是超了，就会以 OutOfSteps 停下，在这里露出来。
    if worst.steps > MOST_STEPS {
        tally.too_long += 1;
        return;
    }
    let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    for _ in 0..3 {
        let system = sandbox(&mut rng);
        let ran = go(&admitted, &system, &mut rng, tally, &|| text.clone());
        tally.runs += 1;
        if let Err(stop) = &ran.outcome {
            panic!("不该停：{stop:?}，花了 {} 步，上界 {}\n{text}\n{system:?}", ran.steps, worst.steps);
        }
        assert!(ran.steps <= worst.steps && ran.bytes <= worst.bytes, "{text}");
        tally.exact += u32::from(ran.steps == worst.steps);
        tally.closest = tally.closest.max(ran.steps as f64 / worst.steps as f64);
    }
}

/// 把一个程序里的函数挪到几个模块里，什么都不该变：同样放行或者同样被拒，同样的上界，跑出来同样的结论、同样的步数。
/// 模块只存在于写程序的这一侧：接好以后，几丁和解释器看到的还是一个带函数的程序。
fn moved(seed: u64, tally: &mut [u32; 4]) {
    let (flat, files, main) = Gen::split(seed);
    if files.is_empty() {
        return;
    }
    tally[0] += 1;
    tally[1] += u32::from(files.len() > 1);
    let find = |name: &str| files.iter().find(|(n, _)| n == name).map(|(n, text)| wye_syntax::Found { file: format!("{n}.wye"), text: text.clone() });
    let shown = || format!("{flat}\n── 分开写 ──\n{}{main}", files.iter().map(|(n, t)| format!("{n}.wye：{t}\n")).collect::<String>());
    let at = Default::default();
    // 一路走到几丁放行；走不到的，说出是停在哪一层。
    let compile = |typed: Result<wye_core::ir::Program, wye_syntax::Diag>| -> Result<chitin::Admitted, &'static str> {
        let mut program = typed.map_err(|_| "类型")?;
        wye_perms::check_on_this_stack(&program).map_err(|_| "权限")?;
        wye_bounds::prove_on_this_stack(&mut program);
        let worst = wye_bounds::measure_on_this_stack(&program).map_err(|_| "预算")?;
        program.contract.steps = Some(Limit { value: worst.steps, at });
        program.contract.bytes = Some(Limit { value: worst.bytes, at });
        let admitted = chitin::admit_on_this_stack(&pack::encode(&program).unwrap()).unwrap_or_else(|e| panic!("前端放行了，几丁没有：{e}\n{}", shown()));
        assert_eq!((admitted.steps(), admitted.bytes()), (worst.steps, worst.bytes));
        Ok(admitted)
    };
    let together = compile(wye_types::check_source(&flat));
    let apart = compile(wye_types::check_sources(&mut wye_syntax::Sources::new("t.wye", main.as_str()), &find));
    let (together, apart) = match (together, apart) {
        (Ok(a), Ok(b)) => (a, b),
        (Err(a), Err(b)) if a == b => return,
        (a, b) => panic!("两种写法不一样：{:?} 和 {:?}\n{}", a.map(|p| p.steps()), b.map(|p| p.steps()), shown()),
    };
    assert_eq!((together.steps(), together.bytes()), (apart.steps(), apart.bytes()), "{}", shown());
    assert_eq!(together.program().funcs.len(), apart.program().funcs.len(), "{}", shown());
    // 自己定义的类型写在哪个文件里、谁先谁后，接好以后的类型表都是同一张（名字不算：模块里的带着模块名）。
    assert_eq!(together.program().types, apart.program().types, "{}", shown());
    tally[2] += 1;
    if together.steps() > MOST_STEPS {
        return;
    }
    let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    for _ in 0..2 {
        let system = sandbox(&mut rng);
        // 修复动手的那份环境两边要一样：各用一个从同一处出发的随机数。
        let (mut one, mut two, mut unused) = (Rng(rng.0), Rng(rng.0), Tally::default());
        let (a, b) = (go(&together, &system, &mut one, &mut unused, &shown), go(&apart, &system, &mut two, &mut unused, &shown));
        assert_eq!(a, b, "{}\n{system:?}", shown());
        tally[3] += 1;
    }
}

/// 同一个程序，泛型函数写成泛型的，和照着用到的每种类型各手写一个普通函数：两种写法是一回事。
/// 不光是同样放行或者同样被拒、同样的上界：打出来的包一个字节不差，节点分不出哪个是用泛型写的。
fn by_hand(seed: u64, tally: &mut [u32; 4]) {
    let marked = Gen::marked(seed);
    if !marked.any() {
        return;
    }
    tally[0] += 1;
    let (generic, plain) = (marked.generic(), marked.by_hand());
    let shown = || format!("{generic}\n── 手写 ──\n{plain}");
    let at = Default::default();
    // 一路走到打成包、几丁放行；走不到的，说出是停在哪一层。
    let compile = |text: &str| -> Result<(Vec<u8>, chitin::Admitted), &'static str> {
        let mut program = match wye_types::check_source(text) {
            Ok(program) => program,
            Err(d) if d.msg.contains("永远走不到") => return Err("类型"),
            Err(d) => panic!("造出来的程序类型就不对（{}）：\n{text}", d.msg),
        };
        wye_perms::check_on_this_stack(&program).map_err(|_| "权限")?;
        wye_bounds::prove_on_this_stack(&mut program);
        let worst = wye_bounds::measure_on_this_stack(&program).map_err(|_| "预算")?;
        program.contract.steps = Some(Limit { value: worst.steps, at });
        program.contract.bytes = Some(Limit { value: worst.bytes, at });
        let package = pack::encode(&program).unwrap();
        let admitted = chitin::admit_on_this_stack(&package).unwrap_or_else(|e| panic!("前端放行了，几丁没有：{e}\n{}", shown()));
        assert_eq!((admitted.steps(), admitted.bytes()), (worst.steps, worst.bytes));
        Ok((package, admitted))
    };
    let ((package, generic_one), (package_by_hand, plain_one)) = match (compile(&generic), compile(&plain)) {
        (Ok(a), Ok(b)) => (a, b),
        (Err(a), Err(b)) if a == b => return,
        (a, b) => panic!("两种写法不一样：{:?} 和 {:?}\n{}", a.map(|p| p.1.steps()), b.map(|p| p.1.steps()), shown()),
    };
    assert_eq!((generic_one.steps(), generic_one.bytes()), (plain_one.steps(), plain_one.bytes()), "{}", shown());
    assert!(package == package_by_hand, "两个包不一样\n{}", shown());
    tally[1] += 1;
    tally[2] += u32::from(generic_one.program().funcs.iter().any(|f| f.contract.is_some()));
    if generic_one.steps() > MOST_STEPS {
        return;
    }
    // 包都一样了，跑出来自然一样；跑一次是看照着类型出的那几份真的跑得起来。
    let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let system = sandbox(&mut rng);
    let (mut one, mut two, mut unused) = (Rng(rng.0), Rng(rng.0), Tally::default());
    let (a, b) = (go(&generic_one, &system, &mut one, &mut unused, &shown), go(&plain_one, &system, &mut two, &mut unused, &shown));
    assert_eq!(a, b, "{}\n{system:?}", shown());
    tally[3] += 1;
}

/// 探针带着的理由改一处：前端和几丁各自核对，说的得是一回事；两边都还放行的，跑几次，不许超、不许走到不该出现的情况。
/// 用了缓冲区的探针，往里加、按下标取和改都靠理由——改坏了还放行的话，解释器会停在“缓冲区满了”“下标越界”上。
fn tampered_probe(program: &Program, seed: u64, max: [usize; 2], tally: &mut [u32; 25], text: &str) {
    let mut rng = Rng(seed.wrapping_mul(0xd6e8_feb8_6659_fd93) | 1);
    let at = Default::default();
    let arrays = program.uses_arrays();
    for _ in 0..3 {
        let mut changed = program.clone();
        (0..1 + rng.below(2)).for_each(|_| {
            if !changed.proofs.is_empty() {
                tamper(&mut changed, &mut rng)
            }
        });
        if changed.proofs == program.proofs && changed.invariants == program.invariants && changed.moving == program.moving {
            continue;
        }
        tally[10] += 1;
        changed.contract.steps = Some(Limit { value: u64::MAX, at });
        changed.contract.bytes = arrays.then_some(Limit { value: u64::MAX, at });
        let shown = || format!("{text}\n原来的理由：{:?}\n{:?}\n改成了：{:?}\n{:?}\n算上可变的变量：{}", program.proofs, program.invariants, changed.proofs, changed.invariants, changed.moving);
        let front = wye_bounds::measure_on_this_stack(&changed);
        let back = chitin::check_on_this_stack(changed.clone());
        let (worst, admitted) = match (front, back) {
            (Ok(worst), Ok(admitted)) => (worst, admitted),
            (Err(_), Err(refusal)) => {
                assert_eq!(refusal.layer, Layer::Bounds, "{refusal}\n{}", shown());
                tally[11] += 1;
                continue;
            }
            (Ok(worst), Err(refusal)) => panic!("理由改过以后，前端放行（{} 步），几丁拒了：{refusal}\n{}", worst.steps, shown()),
            (Err(d), Ok(admitted)) => panic!("理由改过以后，前端拒了（{}），几丁放行（{} 步）\n{}", d.msg, admitted.steps(), shown()),
        };
        assert_eq!((admitted.steps(), admitted.bytes()), (worst.steps, worst.bytes), "{}", shown());
        tally[12] += 1;
        if worst.steps > MOST_STEPS {
            continue;
        }
        for _ in 0..3 {
            let texts: Vec<String> = max.iter().map(|max| input(&mut rng, *max)).collect();
            let refs: Vec<&str> = texts.iter().map(String::as_str).collect();
            let (outcome, steps) = call_with_on_this_stack(&admitted, &refs, &gen::outside);
            assert!(steps <= worst.steps, "{}\n{texts:?}", shown());
            match &outcome {
                Ok(_) | Err(Stop::InputTooLong) => {}
                Err(Stop::Unavailable(why)) if (why.contains("x_liar") || why.contains("x_tall")) && why.contains("不守它的保证") => {}
                Err(stop) => panic!("理由改过以后还放行，跑起来却停了：{stop:?}\n{}\n{texts:?}", shown()),
            }
        }
    }
}

/// 几丁拒它，只是因为最坏的步数大到 `u64` 写不下了：预算已经给到了最大，没有更宽的可给。
fn beyond(refusal: &chitin::Refusal) -> bool {
    let steps = refusal.msg.strip_prefix("最坏要 ").and_then(|rest| rest.split_once(" 步")).and_then(|(n, _)| n.parse::<u128>().ok());
    refusal.layer == Layer::Bounds && steps.is_some_and(|n| n > u128::from(u64::MAX))
}

/// 一个探针，多半用了公理，五个里有三个可以用缓冲区。前端和几丁各算各的，说的要一样；再拿几种“外面的代码”各跑几次。
///
/// 记数：造了几个、用了公理的放行几个、被拒几个、跑了几次、外面的代码不守保证被看出来几次、没有给出外面的代码几次、
/// 交出来的不是说好的那种值几次、公理贵一步最坏的步数跟着多了的几个；用了缓冲区的放行几个、被拒几个；
/// 把理由改坏几回、两边都拒几回、两边都还放行几回；放行的里面靠理由往缓冲区里加、改的几个。
/// 再往后：有函数调用自己的放行几个、被拒几个、多许一遍跟着变贵的几个、拿掉“最深几层”的几个；
/// 执行起来套得太深、类型那一层就拒的几个；多许一遍（或者公理贵一步）以后步数大到写不下的几回；有函数收缓冲区的放行几个、被拒几个；
/// 往外面给的缓冲区里写的放行几个（其中写的是字节的几个）、被拒几个。
fn trusting(seed: u64, tally: &mut [u32; 25]) {
    let (text, max) = Gen::probe(seed, "t");
    let mut program = match wye_types::check_source(&text) {
        Ok(program) => program,
        Err(d) if d.msg.contains("永远走不到") => return,
        // 调用自己的函数每多跑一层，里面套的层数就再加一遍：随机写的会超过上限。几丁那一侧也拒，由 `chitin/tests/tamper.rs` 看着。
        Err(d) if d.msg.contains("执行起来套得太深") && text.contains(" decreases ") => {
            tally[18] += 1;
            return;
        }
        Err(d) => panic!("造出来的探针类型就不对（{}）：\n{text}", d.msg),
    };
    tally[0] += 1;
    wye_perms::check_on_this_stack(&program).unwrap_or_else(|d| panic!("造出来的探针权限就不对（{}）：\n{text}", d.msg));
    let uses = program.axioms().count();
    assert_eq!(uses > 0, text.contains("axiom fn"), "{text}");
    let at = Default::default();
    // 用了数组的探针要写内存预算，别的不许写。
    let arrays = program.uses_arrays();
    wye_bounds::prove_on_this_stack(&mut program);
    let Ok(worst) = wye_bounds::measure_on_this_stack(&program) else {
        program.contract.steps = Some(Limit { value: u64::MAX, at });
        program.contract.bytes = arrays.then_some(Limit { value: u64::MAX, at });
        tally[9] += u32::from(program.uses_buffers());
        tally[21] += u32::from(gen::lends(&program));
        tally[24] += u32::from(program.outs > 0);
        tally[15] += u32::from(program.uses_recursion());
        let refusal = chitin::check_on_this_stack(program).expect_err(&text);
        assert_eq!(refusal.layer, Layer::Bounds, "{refusal}\n{text}");
        tally[2] += u32::from(uses > 0);
        return;
    };
    program.contract.steps = Some(Limit { value: worst.steps, at });
    program.contract.bytes = arrays.then_some(Limit { value: worst.bytes, at });
    wye_bounds::check_on_this_stack(&program).unwrap();
    // 探针打不成包，用了公理的更不行：外面的代码到不了节点上。
    assert!(pack::encode(&program).is_none(), "{text}");
    let admitted = chitin::check_on_this_stack(program.clone()).unwrap_or_else(|e| panic!("前端放行了，几丁没有：{e}\n{text}"));
    assert_eq!((admitted.steps(), admitted.bytes()), (worst.steps, worst.bytes), "{text}");
    tally[8] += u32::from(program.uses_buffers());
    tally[20] += u32::from(gen::lends(&program));
    tally[22] += u32::from(program.outs > 0);
    tally[23] += u32::from(gen::writes_bytes(&program));
    tally[13] += u32::from(program.proofs.iter().any(|p| matches!(p.what, What::Room | What::Place)));
    // 用了缓冲区的探针总是把可变的变量算进关系里；别的探针和以前一样。
    assert!(!program.uses_buffers() || program.moving, "{text}");
    tampered_probe(&program, seed, max, tally, &text);
    program.contract.steps = Some(Limit { value: worst.steps - 1, at });
    assert!(chitin::check_on_this_stack(program.clone()).is_err(), "{text}");
    // 调用自己的函数：遍数多一遍，最坏的步数不会变少；少一遍，不会变多；把“最深几层、最多几次”整个拿掉，几丁不放行。
    if program.uses_recursion() {
        tally[14] += 1;
        let free = Some(Limit { value: u64::MAX, at });
        let mut more = program.clone();
        more.contract.steps = free;
        more.funcs.iter_mut().filter_map(|f| f.recur.as_mut()).for_each(|r| r.calls += 1);
        match chitin::check_on_this_stack(more) {
            Ok(again) => {
                assert!(again.steps() >= worst.steps, "{text}");
                tally[16] += u32::from(again.steps() > worst.steps);
            }
            Err(e) if beyond(&e) => tally[19] += 1,
            Err(e) => panic!("多许一遍就不放行了：{e}\n{text}"),
        }
        let mut fewer = program.clone();
        fewer.contract.steps = free;
        if fewer.funcs.iter().filter_map(|f| f.recur.as_ref()).all(|r| r.calls > 1) {
            fewer.funcs.iter_mut().filter_map(|f| f.recur.as_mut()).for_each(|r| r.calls -= 1);
            let again = chitin::check_on_this_stack(fewer).unwrap_or_else(|e| panic!("少许一遍就不放行了：{e}\n{text}"));
            assert!(again.steps() <= worst.steps, "{text}");
        }
        let mut bare = program.clone();
        bare.contract.steps = free;
        bare.funcs.iter_mut().for_each(|f| f.recur = None);
        let refusal = chitin::check_on_this_stack(bare).expect_err(&text);
        assert_eq!(refusal.layer, Layer::Types, "{refusal}\n{text}");
        tally[17] += 1;
    }
    // 公理说的步数多一步，最坏的步数不会变少（调用不在最坏的那条路上、在一圈也不转的循环里的，不变）：它是照写的数记进去的。
    if uses > 0 {
        tally[1] += 1;
        let mut dearer = program.clone();
        dearer.funcs.iter_mut().filter_map(|f| f.outside.as_mut()).for_each(|o| o.steps += 1);
        dearer.contract.steps = Some(Limit { value: u64::MAX, at });
        match chitin::check_on_this_stack(dearer) {
            Ok(again) => {
                assert!(again.steps() >= worst.steps, "{text}");
                tally[7] += u32::from(again.steps() > worst.steps);
            }
            Err(e) if beyond(&e) => tally[19] += 1,
            Err(e) => panic!("公理贵了一步就不放行了：{e}\n{text}"),
        }
    }
    if worst.steps > MOST_STEPS {
        return;
    }
    let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    // 交出来的不是说好的那种值。
    let wrong = |name: &str, _: &[Datum]| Some(if name == "x_odd" { Datum::Int(1) } else { Datum::Bool(true) });
    for _ in 0..4 {
        let texts: Vec<String> = max.iter().map(|max| input(&mut rng, *max)).collect();
        let refs: Vec<&str> = texts.iter().map(String::as_str).collect();
        tally[3] += 1;
        let (outcome, steps) = call_with_on_this_stack(&admitted, &refs, &gen::outside);
        assert!(steps <= worst.steps, "{text}\n{texts:?}");
        let asked = match &outcome {
            Ok(_) | Err(Stop::InputTooLong) => false,
            Err(Stop::Unavailable(why)) if (why.contains("x_liar") || why.contains("x_tall")) && why.contains("不守它的保证") => {
                tally[4] += 1;
                true
            }
            Err(stop) => panic!("不该停：{stop:?}\n{text}\n{texts:?}"),
        };
        // 没有给出外面的代码：没走到公理的，结果和步数一点不变；走到了的，停在头一条公理上。
        let (bare, bare_steps) = call_on_this_stack(&admitted, &refs);
        assert!(bare_steps <= worst.steps, "{text}\n{texts:?}");
        match &bare {
            Err(Stop::Unavailable(why)) if why.contains("这里没有提供公理") => {
                assert!(uses > 0, "{text}");
                tally[5] += 1;
            }
            _ => assert!(!asked && bare == outcome && bare_steps == steps, "{text}\n{texts:?}"),
        }
        let (odd, odd_steps) = call_with_on_this_stack(&admitted, &refs, &wrong);
        assert!(odd_steps <= worst.steps, "{text}\n{texts:?}");
        match &odd {
            Err(Stop::Unavailable(why)) if why.contains("交出来的不是它说的") => {
                assert!(matches!(&bare, Err(Stop::Unavailable(_))), "{text}\n{texts:?}");
                tally[6] += 1;
            }
            _ => assert!(odd == bare && odd_steps == bare_steps, "{text}\n{texts:?}"),
        }
    }
}

/// 给探针的一段文字：不超过 `max` 字节，偶尔多一点点。
fn input(rng: &mut Rng, max: usize) -> String {
    const PARTS: [&str; 20] = ["", "a", ",", ":", " ", "\n", "=", "0", "7", "17", "-3", "9223372036854775807", "-9223372036854775808", "yes", "一", "PermitRootLogin", "x:y:z", "a a a", "1000000001", "12"];
    let mut out = String::new();
    let want = [0, 1, 2, max / 2, max, max, max + 3][rng.below(7)];
    while out.len() < want {
        out += PARTS[rng.below(PARTS.len())];
        if rng.chance(15) {
            break;
        }
    }
    if rng.chance(95) {
        while out.len() > max {
            out.pop();
        }
    }
    out
}

#[test]
fn probes_that_trust_outside_code_agree_too() {
    let count: u64 = std::env::var("WYE_RANDOM").ok().and_then(|n| n.parse().ok()).unwrap_or(3_000);
    let first: u64 = std::env::var("WYE_SEED").ok().and_then(|n| n.parse().ok()).unwrap_or(1);
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get() as u64);
    let tallies: Vec<[u32; 25]> = std::thread::scope(|s| {
        let workers: Vec<_> = (0..threads)
            .map(|t| {
                s.spawn(move || {
                    let mut tally = [0; 25];
                    let work = || {
                        (0..count).filter(|i| i % threads == t).for_each(|i| trusting((first + i).wrapping_mul(0x2545_f491_4f6c_dd1d), &mut tally));
                        Ok(())
                    };
                    wye_syntax::stack::on_own_stack(work).unwrap();
                    tally
                })
            })
            .collect();
        workers.into_iter().map(|w| w.join().unwrap()).collect()
    });
    let sum = |i: usize| tallies.iter().map(|t| t[i]).sum::<u32>();
    println!("探针 {} 个：用了公理的放行 {} 个（{} 个的最坏步数里真的有公理的那一笔）、拒绝 {} 个；调用 {} 次：外面的代码不守保证被看出来 {} 次，没有给出外面的代码停下 {} 次，交出来的不是说好的那种值停下 {} 次", sum(0), sum(1), sum(7), sum(2), sum(3), sum(4), sum(5), sum(6));
    assert!(sum(1) as u64 * 20 > count && sum(7) as u64 * 30 > count && sum(2) as u64 * 30 > count && sum(4) > 0 && sum(5) > 0 && sum(6) > 0, "{} {} {} {} {}", sum(1), sum(2), sum(4), sum(5), sum(6));
    println!("缓冲区：放行的里面 {} 个用了（{} 个往里加、改成员靠理由才过），拒绝的里面 {} 个用了；把探针的理由改坏 {} 回：两边都拒 {} 回，两边都还放行 {} 回", sum(8), sum(13), sum(9), sum(10), sum(11), sum(12));
    assert!(sum(8) as u64 * 10 > count && sum(13) as u64 * 15 > count && sum(9) as u64 * 30 > count, "用缓冲区的太少：{} {} {}", sum(8), sum(13), sum(9));
    assert!(sum(11) > 0 && sum(12) > 0, "探针改坏的理由没有测到两头");
    println!("调用自己的函数：放行的里面 {} 个有（{} 个多许一遍、最坏的步数跟着多了），拒绝的里面 {} 个有；把“最深几层、最多几次”拿掉 {} 回，几丁都拒；另有 {} 个执行起来套得太深、类型那一层就拒了，{} 回多许一遍或者公理贵一步以后步数大到写不下", sum(14), sum(16), sum(15), sum(17), sum(18), sum(19));
    println!("把缓冲区借给函数：放行的里面 {} 个有，拒绝的里面 {} 个有", sum(20), sum(21));
    println!("往外面给的缓冲区里写：放行的里面 {} 个（{} 个写的有字节），拒绝的里面 {} 个", sum(22), sum(23), sum(24));
    assert!(sum(22) as u64 * 30 > count && sum(23) as u64 * 60 > count && sum(24) as u64 * 60 > count, "往外写的太少：{} {} {}", sum(22), sum(23), sum(24));
    assert!(sum(14) as u64 * 60 > count && sum(16) as u64 * 80 > count && sum(15) as u64 * 30 > count, "有函数调用自己的太少：{} {} {}", sum(14), sum(16), sum(15));
}

#[test]
fn written_generically_or_by_hand_is_the_same() {
    let count: u64 = std::env::var("WYE_RANDOM").ok().and_then(|n| n.parse().ok()).unwrap_or(3_000);
    let first: u64 = std::env::var("WYE_SEED").ok().and_then(|n| n.parse().ok()).unwrap_or(1);
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get() as u64);
    let tallies: Vec<[u32; 4]> = std::thread::scope(|s| {
        let workers: Vec<_> = (0..threads)
            .map(|t| {
                s.spawn(move || {
                    let mut tally = [0; 4];
                    let work = || {
                        (0..count).filter(|i| i % threads == t).for_each(|i| by_hand((first + i).wrapping_mul(0x2545_f491_4f6c_dd1d), &mut tally));
                        Ok(())
                    };
                    wye_syntax::stack::on_own_stack(work).unwrap();
                    tally
                })
            })
            .collect();
        workers.into_iter().map(|w| w.join().unwrap()).collect()
    });
    let sum = |i: usize| tallies.iter().map(|t| t[i]).sum::<u32>();
    println!("用了泛型函数的 {} 个：泛型的和手写的都放行 {} 个（{} 个里有带契约的），两个包一个字节不差；各跑一次 {} 个，结论和步数都一样", sum(0), sum(1), sum(2), sum(3));
    assert!(sum(0) as u64 * 5 > count && sum(1) as u64 * 12 > count && sum(2) as u64 * 100 > count && sum(3) > 0, "{} {} {} {}", sum(0), sum(1), sum(2), sum(3));
}

#[test]
fn moving_functions_into_modules_changes_nothing() {
    let count: u64 = std::env::var("WYE_RANDOM").ok().and_then(|n| n.parse().ok()).unwrap_or(3_000);
    let first: u64 = std::env::var("WYE_SEED").ok().and_then(|n| n.parse().ok()).unwrap_or(1);
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get() as u64);
    let tallies: Vec<[u32; 4]> = std::thread::scope(|s| {
        let workers: Vec<_> = (0..threads)
            .map(|t| {
                s.spawn(move || {
                    let mut tally = [0; 4];
                    let work = || {
                        (0..count).filter(|i| i % threads == t).for_each(|i| moved((first + i).wrapping_mul(0x2545_f491_4f6c_dd1d), &mut tally));
                        Ok(())
                    };
                    wye_syntax::stack::on_own_stack(work).unwrap();
                    tally
                })
            })
            .collect();
        workers.into_iter().map(|w| w.join().unwrap()).collect()
    });
    let sum = |i: usize| tallies.iter().map(|t| t[i]).sum::<u32>();
    println!("函数分到了模块里的 {} 个（其中 {} 个不止一个模块）：两种写法都放行 {} 个，各跑 {} 次，结论和步数都一样", sum(0), sum(1), sum(2), sum(3));
    assert!(sum(0) as u64 * 3 > count && sum(1) as u64 * 20 > count && sum(2) as u64 * 5 > count && sum(3) > 0, "{} {} {} {}", sum(0), sum(1), sum(2), sum(3));
}

#[test]
fn front_end_chitin_and_the_real_run_agree() {
    let count: u64 = std::env::var("WYE_RANDOM").ok().and_then(|n| n.parse().ok()).unwrap_or(3_000);
    let first: u64 = std::env::var("WYE_SEED").ok().and_then(|n| n.parse().ok()).unwrap_or(1);
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get() as u64);
    let tallies: Vec<Tally> = std::thread::scope(|s| {
        let workers: Vec<_> = (0..threads)
            .map(|t| {
                // 前端各层的公开入口会各开一条线程；套在它自己的栈里，就不用每次都开。
                s.spawn(move || {
                    let mut tally = Tally::default();
                    let work = || {
                        (0..count).filter(|i| i % threads == t).for_each(|i| round((first + i).wrapping_mul(0x2545_f491_4f6c_dd1d), &mut tally));
                        Ok(())
                    };
                    wye_syntax::stack::on_own_stack(work).unwrap();
                    tally
                })
            })
            .collect();
        workers.into_iter().map(|w| w.join().unwrap()).collect()
    });
    let sum = |f: fn(&Tally) -> u32| tallies.iter().map(f).sum::<u32>();
    let (admitted, refused) = (sum(|t| t.admitted), sum(|t| t.refused));
    let closest = tallies.iter().map(|t| t.closest).fold(0.0, f64::max);
    println!("带契约的函数：放行的里面 {} 个有，拒绝的里面 {} 个有", sum(|t| t.with_contracts), sum(|t| t.refused_with_contracts));
    println!("靠关系算出来的：放行的里面 {} 个带着理由（{} 个的契约里写了关系），拒绝的里面 {} 个带着理由（{} 个的契约里写了关系）", sum(|t| t.with_proofs), sum(|t| t.with_relations), sum(|t| t.refused_with_proofs), sum(|t| t.refused_with_relations));
    println!("数组：放行的里面 {} 个用了（{} 个的下标靠理由才过），拒绝的里面 {} 个用了", sum(|t| t.with_arrays), sum(|t| t.with_index_proofs), sum(|t| t.refused_with_arrays));
    println!("按字节看文字：放行的里面 {} 个用了（{} 个没有数组、取字节的下标靠理由才过，{} 个同时算上了可变的变量），拒绝的里面 {} 个用了", sum(|t| t.with_bytes), sum(|t| t.with_byte_proofs), sum(|t| t.with_both_flags), sum(|t| t.refused_with_bytes));
    println!("修复：放行的里面 {} 个是；执行 {} 次：改了 {}（{} 次留下两处以上，去掉 SUID、SGID 位的留下 {} 处），不用改 {}，没改成 {}，改回去了 {}；做了又改回去 {} 次；把回执的交代改坏 {} 回，两边都拒", sum(|t| t.fixes), sum(|t| t.fix_runs), sum(|t| t.done), sum(|t| t.several), sum(|t| t.demoted), sum(|t| t.nothing), sum(|t| t.failed), sum(|t| t.reverted), sum(|t| t.undone), sum(|t| t.unsettled));
    println!("把理由改坏 {} 回（{} 回改的是不变式）：两边都拒 {} 回，两边都还放行 {} 回", sum(|t| t.tampered), sum(|t| t.tampered_invariants), sum(|t| t.tampered_refused), sum(|t| t.tampered_still_fine));
    println!("关系里算上了可变的变量：放行的里面 {} 个（{} 个带着不变式，{} 个里有不变式靠理由过了赋值）", sum(|t| t.moving), sum(|t| t.with_invariants), sum(|t| t.with_kept));
    println!("放行 {admitted}（其中 {} 个带函数，{} 个太长没跑），拒绝 {refused}，造坏了 {}；执行 {} 次：没发现 {}，命中 {}，查不了 {}；正好花到上界 {} 次，最接近的到了 {:.1}%", sum(|t| t.with_functions), sum(|t| t.too_long), sum(|t| t.discarded), sum(|t| t.runs), sum(|t| t.pass), sum(|t| t.hit), sum(|t| t.skipped), sum(|t| t.exact), closest * 100.0);
    // 造出来的程序不能一边倒，不然等于没测。
    assert!(admitted as u64 * 3 > count && refused as u64 * 50 > count, "{admitted} {refused}");
    assert!(sum(|t| t.with_functions) as u64 * 5 > count, "带函数的太少");
    assert!(sum(|t| t.with_contracts) as u64 * 20 > count && sum(|t| t.refused_with_contracts) as u64 * 50 > count, "带契约的太少");
    assert!(sum(|t| t.with_proofs) as u64 * 30 > count && sum(|t| t.with_relations) as u64 * 60 > count, "带理由的太少");
    assert!(sum(|t| t.with_arrays) as u64 * 20 > count && sum(|t| t.refused_with_arrays) as u64 * 50 > count && sum(|t| t.with_index_proofs) as u64 * 300 > count, "用数组的太少");
    println!("自己定义的类型：放行的里面 {} 个用了（{} 个特性位里只有它这一位），拒绝的里面 {} 个用了", sum(|t| t.with_types), sum(|t| t.with_types_alone), sum(|t| t.refused_with_types));
    assert!(sum(|t| t.with_types) as u64 * 10 > count && sum(|t| t.refused_with_types) as u64 * 20 > count && sum(|t| t.with_types_alone) as u64 * 100 > count, "自己定义了类型的太少");
    assert!(sum(|t| t.with_bytes) as u64 * 10 > count && sum(|t| t.refused_with_bytes) as u64 * 20 > count && sum(|t| t.with_byte_proofs) as u64 * 100 > count && sum(|t| t.with_both_flags) as u64 * 1000 > count, "按字节看文字的太少");
    assert!(sum(|t| t.tampered_refused) > 0 && sum(|t| t.tampered_still_fine) > 0, "改坏的理由没有测到两头");
    assert!(sum(|t| t.moving) as u64 * 50 > count && sum(|t| t.with_invariants) as u64 * 100 > count && sum(|t| t.with_kept) as u64 * 300 > count && sum(|t| t.tampered_invariants) > 0, "带不变式的太少");
    assert!(sum(|t| t.fixes) as u64 * 40 > count && sum(|t| t.kept) > 0 && sum(|t| t.nothing) > 0 && sum(|t| t.failed) > 0 && sum(|t| t.reverted) > 0 && sum(|t| t.undone) > 0, "修复没有测到各种结局");
    assert!(sum(|t| t.several) > 0 && sum(|t| t.demoted) > 0 && sum(|t| t.unsettled) > 0, "修复没有测到两种动作、两处改动、改坏的交代");
    assert!(sum(|t| t.pass) > 0 && sum(|t| t.hit) > 0 && sum(|t| t.skipped) > 0 && sum(|t| t.exact) > 0);
}
