//! 可信基清单：一个程序“不越权、会停、不超预算”这几件事成立，靠的是什么。
//!
//! 分成三段：核对过的（不用信写程序的人）、信着的（没有核对，错了上面就不作数）、没有人保证的。
//! 公理一条一条列在“信着的”里：它们是程序自己带来的假设，别的程序没有。
//!
//! 文字由这里的固定代码从核心表示生成。只有四层都通过的程序拿得到（要给出卡片和核对过的上限）。

use wye_core::ir::{ExprKind, Program};
use wye_core::stdlib::Func;
use wye_core::walk;
use wye_perms::card::{size, thousands};
use wye_perms::Card;

use crate::Bounds;

/// 这个程序的可信基清单。
pub fn trust(program: &Program, card: &Card, bounds: &Bounds) -> String {
    let (probe, fix) = (program.is_probe(), program.is_fix());
    let kind = if probe {
        "探针"
    } else if fix {
        "修复"
    } else {
        "检查"
    };
    let axioms = card.axioms();
    let mut out = format!("可信基清单：{kind} {}\n", program.name);

    out += "\n核对过的（写程序的一侧查一遍；几丁照自己的那份规则从头再查一遍，两边都过了才算）\n";
    out += if axioms.is_empty() { "  类型对得上，只调用标准库里有的函数\n" } else { "  类型对得上；调用的只有标准库里有的函数，和下面列出的公理\n" };
    if probe {
        out += "  探针自己什么都不碰：不看文件、端口、进程，不能写、不能联网、不能执行命令\n";
    } else {
        let grants = card.grants();
        out += &if grants.is_empty() { "  什么都不看，只做计算\n".to_string() } else { format!("  能看的就是契约里写的这些，不多不少：{}\n", grants.join("；")) };
        if fix {
            out += &format!("  会改的就是契约里写的这些，每一样最多做一次：{}\n", card.acts().join("；"));
            out += "  动作交出的每份回执，在每条路上恰好交代一次：说“改了”“改回去了”的时候手里一定有回执、这一次拿到的都在里面；说“不用改”“没改成”的时候一份回执都没有拿到过\n";
        }
        out += &format!("  结论只有 {} 种，说明是写死在程序里的；读到的内容不会出现在结论里\n", card.outcomes().len());
    }
    if !axioms.is_empty() {
        out += "  每一处调用公理，给的参数都满足它写的要求（文字不超过 max，数在 requires 的范围里）\n";
    }
    let index = if program.uses_arrays() || crate::indexed(program) { "，下标不会越界" } else { "" };
    out += &format!("  每个循环都有上界；不会除以零，算术不会溢出{index}\n");
    if program.uses_recursion() {
        out += "  调用自己的函数：每调用一次深度至少减 1、减不到下限以下，所以最深几层是定死的；最多进几遍是程序里写的数，用完了就交出写好的那个值\n";
    }
    let memory = match (bounds.bytes(), bounds.arrays()) {
        (0, _) => "不读文件".to_string(),
        (bytes, 0) => format!("最多读进 {} 文件内容", size(bytes)),
        (bytes, arrays) if arrays == bytes => format!("不读文件，数组的账最多 {}", size(bytes)),
        (bytes, arrays) => format!("最多读进 {} 文件内容，数组的账最多 {}", size(bytes - arrays), size(arrays)),
    };
    out += &format!("  最坏 {} 步，不超过预算 {} 步；{memory}\n", thousands(bounds.steps()), thousands(bounds.budget_steps()));
    if program.outs != 0 {
        out += "    （外面给的、往里写的缓冲区也照最多几个成员记在这个账里）\n";
    }
    if !axioms.is_empty() {
        out += "    （这个步数里，公理是照程序里写的数记的，见下面）\n";
    }
    if program.uses_recursion() {
        out += "    （这个步数里，调用自己的函数是照“最多几遍 × 走一遍最坏多少步”记的，通常比真的花的多得多）\n";
    }
    if !program.proofs.is_empty() {
        out += &format!("  带着 {} 条理由：有的地方靠变量之间的关系才算得出来。理由是写程序的一侧找的，不用信——几丁照着它们再算一遍，算不出来就拒\n", program.proofs.len());
    }
    if !program.invariants.is_empty() {
        out += &format!("  带着 {} 条循环不变式：循环里改着的数之间一直成立的关系。也是写程序的一侧找的，不用信——几丁核对它进循环的时候成立、转一圈以后还成立，核对不了就拒\n", program.invariants.len());
    }

    out += "\n信着的：检查器和执行的一方\n";
    out += "  几丁：核对程序的那份代码。它有错，上面“核对过的”就不作数\n";
    out += "  价目表和标准库表：一步是什么、每个函数记多少步、标准库里有哪些函数\n";
    if probe {
        out += "  把探针翻成 Rust 的代码，和它带的那一小段运行时（不经过 Rust、直接出机器码的，换成出机器码的那份代码）：探针是编进别的程序里执行的，翻错了没有第二道拦着\n";
    } else {
        out += "  解释器：照着程序做、照着价目表数步数，到预算就停；结论里的话只从程序里来\n";
        let touched = system_calls(program);
        if !touched.is_empty() {
            out += &format!("  替程序碰系统的那一层（这个程序用到 {}）：契约里写的是哪个文件，碰的就是哪个文件；不跟符号链接，只读普通文件\n", touched.join("、"));
        }
        if fix {
            out += "  动手和撤回：真的改了才交出回执，动手之前记下原样；只有“改了”把改动留下，别的结论、中途停下时已经做的都照原样改回去。这是解释器守的规矩，不是核对出来的\n";
        }
    }

    out += "\n信着的：这个程序自己带来的\n";
    if axioms.is_empty() {
        out += "  没有。它没有用公理：除了标准库，不调用程序外面的任何代码\n";
    } else {
        out += &format!("  公理 {} 条：程序外面的代码，函数体不在这里，没有谁核对过。下面每一行都是程序里写的，照着信的：\n", axioms.len());
        for axiom in axioms {
            out += &format!("    {}\n", axiom.line());
        }
        out += if axioms.iter().any(|a| a.text.is_some()) {
            "  执行时看得住的：它交出来的值是不是说好的那种、在不在保证的范围里、里面的文字有没有比说好的长。不是的话，这一次调用没有结果\n"
        } else {
            "  执行时看得住的：它交出来的值是不是说好的那种、在不在保证的范围里。不是的话，这一次调用没有结果\n"
        };
        out += "  看不住的：它实际花多少步、会不会停、碰了什么。这几样只能去读那段代码\n";
    }

    out += "\n信着的：别人的\n";
    out += "  编译检查器和执行的一方的 Rust 编译器和标准库；操作系统内核；硬件\n";
    out += if program.outs != 0 { "  用这个探针的程序：给它什么文字、拿它的结果做什么，都是那个程序的事；没有结果的那一次，不去用缓冲区里的东西，也是它的事\n" } else if probe { "  用这个探针的程序：给它什么文字、拿它的结果做什么，都是那个程序的事\n" } else { "  用它的那个系统：程序是谁给的（签名）、端口表和进程表是谁采的、哪些文件许看许改（政策）\n" };

    out += "\n没有人保证的\n";
    let right = if probe {
        "这个探针解析得对不对"
    } else if fix {
        "这项修复改得对不对"
    } else {
        "这项检查查得对不对"
    };
    out += &format!("  {right}。检查器只管它不越权、会停、不超预算；逻辑对不对，要读程序\n");
    out
}

/// 程序里用到的、要碰系统的标准库函数，按标准库表里的先后，不重复。
fn system_calls(program: &Program) -> Vec<&'static str> {
    let mut used = Vec::new();
    walk::exprs(program, &mut |e| {
        if let ExprKind::Call(func, _) = &e.kind {
            if func.needs().is_some() && !used.contains(func) {
                used.push(*func);
            }
        }
    });
    Func::ALL.into_iter().filter(|f| used.contains(f)).map(Func::name).collect()
}
