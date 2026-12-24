//! 差分测试：随机造程序、随机造文件，看三方说的是不是一回事。
//!
//! - 前端放行的，几丁独立得出同样的结论：同样的最坏步数、同样的字节数；前端说有问题的，几丁也说有问题。
//! - 真的执行，实际花的步数和读进的字节数不超过算出来的上界；不会走到“不该出现的情况”。
//!
//! 程序是照着语法造的源文本，走完整的一条路：解析、类型、权限、预算、打包、几丁、执行。
//! 想多跑一些：`WYE_RANDOM=200000 cargo test --release -p chitin-run --test random`。

use chitin::Layer;
use chitin_run::{run_on_this_stack, Finding, Listener, Proc, Sandbox};
use wye_core::ir::Limit;
use wye_core::pack;

mod gen;
use gen::{Gen, Rng, DIR, FILES};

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
}

/// 上界超过这么多步的不跑：没开优化时一秒大约只有几千万步。
const MOST_STEPS: u64 = if cfg!(debug_assertions) { 3_000_000 } else { 200_000_000 };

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
    let measured = wye_bounds::measure_on_this_stack(&program);
    let Ok(worst) = measured else {
        // 前端说可能溢出、圈数没有上界：不管预算给多少，几丁也得拒。
        program.contract.steps = Some(Limit { value: u64::MAX, at });
        program.contract.bytes = Some(Limit { value: u64::MAX, at });
        let refusal = chitin::check_on_this_stack(program).expect_err(&text);
        assert_eq!(refusal.layer, Layer::Bounds, "{refusal}\n{text}");
        tally.refused += 1;
        tally.refused_with_contracts += u32::from(contracted);
        return;
    };
    program.contract.steps = Some(Limit { value: worst.steps, at });
    program.contract.bytes = Some(Limit { value: worst.bytes, at });
    wye_bounds::check_on_this_stack(&program).unwrap();

    let package = pack::encode(&program).unwrap();
    let admitted = chitin::admit_on_this_stack(&package).unwrap_or_else(|e| panic!("前端放行了，几丁没有：{e}\n{text}"));
    assert_eq!((admitted.steps(), admitted.bytes()), (worst.steps, worst.bytes), "{text}");
    program.contract.steps = Some(Limit { value: worst.steps - 1, at });
    assert!(chitin::check_on_this_stack(program).is_err(), "{text}");
    tally.admitted += 1;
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
        let ran = run_on_this_stack(&admitted, &system);
        tally.runs += 1;
        match &ran.outcome {
            Ok(Finding::Pass) => tally.pass += 1,
            Ok(Finding::Hit(_)) => tally.hit += 1,
            Ok(Finding::Skipped(_)) => tally.skipped += 1,
            Err(stop) => panic!("不该停：{stop:?}，花了 {} 步，上界 {}\n{text}\n{system:?}", ran.steps, worst.steps),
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
    tally[2] += 1;
    if together.steps() > MOST_STEPS {
        return;
    }
    let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    for _ in 0..2 {
        let system = sandbox(&mut rng);
        let (a, b) = (run_on_this_stack(&together, &system), run_on_this_stack(&apart, &system));
        assert_eq!((&a.outcome, a.steps, a.bytes), (&b.outcome, b.steps, b.bytes), "{}\n{system:?}", shown());
        tally[3] += 1;
    }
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
    println!("放行 {admitted}（其中 {} 个带函数，{} 个太长没跑），拒绝 {refused}，造坏了 {}；执行 {} 次：没发现 {}，命中 {}，查不了 {}；正好花到上界 {} 次，最接近的到了 {:.1}%", sum(|t| t.with_functions), sum(|t| t.too_long), sum(|t| t.discarded), sum(|t| t.runs), sum(|t| t.pass), sum(|t| t.hit), sum(|t| t.skipped), sum(|t| t.exact), closest * 100.0);
    // 造出来的程序不能一边倒，不然等于没测。
    assert!(admitted as u64 * 3 > count && refused as u64 * 50 > count, "{admitted} {refused}");
    assert!(sum(|t| t.with_functions) as u64 * 5 > count, "带函数的太少");
    assert!(sum(|t| t.with_contracts) as u64 * 20 > count && sum(|t| t.refused_with_contracts) as u64 * 50 > count, "带契约的太少");
    assert!(sum(|t| t.pass) > 0 && sum(|t| t.hit) > 0 && sum(|t| t.skipped) > 0 && sum(|t| t.exact) > 0);
}
