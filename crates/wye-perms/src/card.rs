//! 卡片：一项检查（或者修复）能碰什么、会改什么、会说什么，写成人看得懂的话。
//!
//! 管理员签字之前看的就是它。文字由这里的固定代码生成，不用模型自己的描述；
//! 里面出现的路径和说明都过了 `wye_core::rules`，没有看不见的字符，也没有会让人看错的写法。
//!
//! 卡片只能从权限检查里拿到：拿得到卡片，说明程序用到的和卡片上写的一样多。
//!
//! 这一层只核对了权限，所以 [`Card::text`] 的最后一段（声明的上限）标着“还没有核对”。
//! 上限由下一层（`wye-bounds`）核对；核对过的整张卡片是它拿 [`Card::head`] 接上自己那一段拼出来的。

use wye_core::ir::Program;
use wye_core::outside::{self, Written};

/// 结论的种类。
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    /// 命中：查到了问题。
    Hit,
    /// 查不了。
    Skipped,
    /// 没有发现问题。
    Pass,
    /// 修复：改了。只有这一种结论会把改动留下，而且要拿一份回执才写得出来。
    Done,
    /// 修复：不用改。什么都没有改。
    Nothing,
    /// 修复：没改成。什么都没有改。
    Failed,
    /// 修复：没改成，已经做的改回去了。
    Reverted,
}

/// 检查可能给出的一种结论。`Pass` 没有说明。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Outcome {
    pub kind: Kind,
    pub message: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Card {
    name: String,
    reads: Vec<String>,
    stats: Vec<String>,
    /// 会被去掉“其他用户可写”的文件。只有修复有。
    tightens: Vec<String>,
    /// 会被去掉 SUID、SGID 位的文件。只有修复有。
    demotes: Vec<String>,
    fix: bool,
    ports: bool,
    procs: bool,
    steps: Option<u64>,
    bytes: Option<u64>,
    total: bool,
    outcomes: Vec<Outcome>,
    /// 探针的参数各最长多少字节，和它交出来的类型。检查没有。
    probe: Option<(Vec<u64>, String)>,
    /// 探针往外面给的哪几个缓冲区里写：名字、成员是什么、最多几个。
    outs: Vec<(String, String, u64)>,
    /// 程序用到的公理：外面的代码，没有核对。只有探针可能有。
    axioms: Vec<Written>,
}

impl Card {
    /// 只有权限检查通过之后才造得出来。
    pub(crate) fn new(program: &Program, mut outcomes: Vec<Outcome>) -> Card {
        let c = &program.contract;
        // 命中的排前面，然后是查不了，最后是没有问题；同一种里按程序里出现的先后。
        outcomes.sort_by_key(|o| o.kind);
        Card {
            name: program.name.clone(),
            reads: c.reads.iter().map(|g| g.path.clone()).collect(),
            stats: c.stats.iter().map(|g| g.path.clone()).collect(),
            tightens: c.tightens.iter().map(|g| g.path.clone()).collect(),
            demotes: c.demotes.iter().map(|g| g.path.clone()).collect(),
            fix: program.is_fix(),
            ports: c.ports.is_some(),
            procs: c.procs.is_some(),
            steps: c.steps.map(|l| l.value),
            bytes: c.bytes.map(|l| l.value),
            total: c.total,
            outcomes,
            probe: program.is_probe().then(|| (program.params.clone(), program.ret.to_string())),
            outs: program.out_ids().filter_map(|id| Some((program.locals.get(id as usize)?.name.clone(), program.buffer(id)?))).map(|(name, (item, max))| (name, item.to_string(), u64::from(max))).collect(),
            axioms: outside::written(program),
        }
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    /// 可能给出的全部结论。
    pub fn outcomes(&self) -> &[Outcome] {
        &self.outcomes
    }

    /// 能碰的东西，一样一行。什么都不碰时是空的。
    pub fn grants(&self) -> Vec<String> {
        let mut out: Vec<String> = self.reads.iter().map(|p| if p.ends_with('/') { format!("读内容：{p} 下面的每个文件（不进子目录）") } else { format!("读内容：{p}") }).collect();
        out.extend(self.stats.iter().map(|p| format!("看属性：{p}")));
        if self.ports {
            out.push("看监听端口表".to_string());
        }
        if self.procs {
            out.push("看进程表".to_string());
        }
        out
    }

    /// 信着的东西：程序用到的公理，一条一行。没有核对过。
    pub fn axioms(&self) -> &[Written] {
        &self.axioms
    }

    /// 会做的动作，一样一行。检查没有。
    pub fn acts(&self) -> Vec<String> {
        self.tightens.iter().map(|p| format!("去掉“其他用户可写”：{p}")).chain(self.demotes.iter().map(|p| format!("去掉 SUID、SGID 位：{p}"))).collect()
    }

    /// 这是不是一项修复的卡片。
    pub fn is_fix(&self) -> bool {
        self.fix
    }

    /// 声明的上限。
    pub fn limits(&self) -> Vec<String> {
        let mut out = Vec::new();
        if let Some(n) = self.steps {
            out.push(format!("最多 {} 步", thousands(n)));
        }
        if let Some(n) = self.bytes {
            out.push(format!("最多占用 {} 内存", size(n)));
        }
        if self.total {
            out.push("一定终止".to_string());
        }
        out
    }

    /// 整张卡片。最后一段是契约里声明的上限，这一层没有核对它。
    pub fn text(&self) -> String {
        let mut out = self.head();
        out += "\n声明的上限（还没有核对）\n";
        let limits = self.limits();
        out += &if limits.is_empty() { "  没有声明\n".to_string() } else { format!("  {}\n", limits.join("；")) };
        out
    }

    /// 卡片上这一层核对过的部分：能碰什么、碰不了什么、会给出哪些结论。
    pub fn head(&self) -> String {
        if let Some((params, ret)) = &self.probe {
            let params: Vec<String> = params.iter().map(|max| format!("一段文字，最长 {}", size(*max))).collect();
            // 公理交出来的文字，核对的一方说不出是从哪里来的：照实写，不说成“都是切出来的”。
            let texts = if self.axioms.iter().any(|a| a.text.is_some()) { "里面的文字是从给它的文字里切出来的、写在程序里的，或者下面那几个外面的函数交出来的" } else { "里面的文字都是从给它的文字里切出来的，或者写在程序里的" };
            let mut out = format!("探针 {}\n\n给它\n  {}\n\n还你\n  {ret}（{texts}）\n", self.name, params.join("\n  "));
            for (name, item, max) in &self.outs {
                out += &format!("  往你给的缓冲区 {name} 里写：{item}，最多 {} 个（进来的时候先清空；没有结果的那一次，里面的东西不作数）\n", thousands(*max));
            }
            if self.axioms.is_empty() {
                out += "\n碰不了的东西\n  什么都不碰：不看文件、端口、进程，不能写、不能联网、不能执行命令\n";
            } else {
                out += "\n信着的东西（没有核对：这几个函数是程序外面的代码；它们保证什么、一次花多少步，是程序里写的，没有谁查过）\n";
                for axiom in &self.axioms {
                    out += &format!("  {}\n", axiom.line());
                }
                out += "\n碰不了的东西\n  探针自己什么都不碰：不看文件、端口、进程，不能写、不能联网、不能执行命令。上面那几个外面的函数做什么，这里管不了\n";
            }
            return out;
        }
        let grants = self.grants();
        let mut out = String::new();
        if self.fix {
            out += &format!("修复 {}\n", self.name);
            out += "\n会改的东西（已核对：程序能做的动作就是这些，每一样最多做一次）\n";
            for a in self.acts() {
                out += &format!("  {a}\n");
            }
            out += "\n能看的东西（已核对：程序用到的就是这些，不多不少）\n";
            if grants.is_empty() {
                out += "  什么都不看\n";
            }
        } else {
            out += &format!("检查 {}\n", self.name);
            out += "\n能碰的东西（已核对：程序用到的就是这些，不多不少）\n";
            if grants.is_empty() {
                out += "  什么都不碰，只做计算\n";
            }
        }
        for g in &grants {
            out += &format!("  {g}\n");
        }
        if self.fix {
            out += "\n做不了的事\n  别的文件一律不看、不改；不能改内容、不能删东西、不能放宽权限、不能联网、不能执行命令\n";
            out += "\n改动怎么交代（已核对：动作交出的每份回执，在每条路上恰好交代一次）\n  给出“改了”“没改成，改回去了”的时候手里一定有回执，这一次拿到的回执都在里面；给出“不用改”“没改成”的时候一份回执都没有拿到过\n";
            out += "\n怎么撤回（执行它的程序守的规矩，不是这里核对的）\n  真的改了才交出回执，动手之前记下原样。给出“改了”，这一次的改动都留下，各交出一份撤回的凭据；给出别的结论、中途停下，已经做的都照原样改回去\n";
        } else {
            out += "\n碰不了的东西\n  别的文件一律看不了；不能写、不能联网、不能执行命令\n";
        }
        out += &format!("\n会给出的结论（已核对：只有这 {} 种；读到的内容不会出现在结论里）\n", self.outcomes.len());
        for o in &self.outcomes {
            out += &match o.kind {
                Kind::Hit => format!("  命中：{}\n", o.message),
                Kind::Skipped => format!("  查不了：{}\n", o.message),
                Kind::Pass => "  没有发现问题\n".to_string(),
                Kind::Done => format!("  改了：{}\n", o.message),
                Kind::Nothing => format!("  不用改：{}\n", o.message),
                Kind::Failed => format!("  没改成：{}\n", o.message),
                Kind::Reverted => format!("  没改成，改回去了：{}\n", o.message),
            };
        }
        out
    }

    /// 一行话的版本。
    pub fn line(&self) -> String {
        let limits = self.limits();
        let limits = if limits.is_empty() { "没有声明上限".to_string() } else { format!("声明的上限（还没有核对）：{}", limits.join("、")) };
        format!("{}；{limits}", self.summary())
    }

    /// 一行话里这一层核对过的部分。
    pub fn summary(&self) -> String {
        if let Some((params, ret)) = &self.probe {
            let params: Vec<String> = params.iter().map(|max| size(*max)).collect();
            let touches = if self.axioms.is_empty() {
                "什么都不碰".to_string()
            } else {
                format!("自己什么都不碰，信着 {} 条公理（{}）", self.axioms.len(), self.axioms.iter().map(|a| a.name.as_str()).collect::<Vec<_>>().join("、"))
            };
            let outs: String = self.outs.iter().map(|(name, item, max)| format!("，往缓冲区 {name} 里写最多 {} 个 {item}", thousands(*max))).collect();
            return format!("探针，输入最长 {}，给出 {ret}{outs}；{touches}", params.join("、"));
        }
        let mut parts = Vec::new();
        if !self.tightens.is_empty() {
            parts.push(format!("会去掉 {} 的“其他用户可写”", self.tightens.join("、")));
        }
        if !self.demotes.is_empty() {
            parts.push(format!("会去掉 {} 的 SUID、SGID 位", self.demotes.join("、")));
        }
        if !self.reads.is_empty() {
            parts.push(format!("读 {}", self.reads.join("、")));
        }
        if !self.stats.is_empty() {
            parts.push(format!("看属性 {}", self.stats.join("、")));
        }
        if self.ports {
            parts.push("看监听端口表".to_string());
        }
        if self.procs {
            parts.push("看进程表".to_string());
        }
        if parts.is_empty() {
            parts.push("什么都不碰".to_string());
        }
        if self.fix {
            parts.insert(0, "修复".to_string());
        }
        parts.push(format!("{} 种结论", self.outcomes.len()));
        parts.join("；")
    }
}

/// 20000 → `20,000`。
pub fn thousands(n: u64) -> String {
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

/// 262144 → `256 KB`；不是整数倍的照实写字节数。
pub fn size(n: u64) -> String {
    const UNITS: [(u64, &str); 3] = [(1 << 30, "GB"), (1 << 20, "MB"), (1 << 10, "KB")];
    match UNITS.iter().find(|(unit, _)| n >= *unit && n % unit == 0) {
        Some((unit, name)) => format!("{} {name}", thousands(n / unit)),
        None => format!("{} 字节", thousands(n)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numbers_read_naturally() {
        assert_eq!([0, 7, 999, 1000, 20_000, 1_234_567].map(thousands), ["0", "7", "999", "1,000", "20,000", "1,234,567"]);
        assert_eq!(thousands(u64::MAX), "18,446,744,073,709,551,615");
        assert_eq!([0, 1, 1023, 1024, 1025, 256 << 10, 1 << 20, 3 << 29, 1 << 30, 5 << 40].map(size), ["0 字节", "1 字节", "1,023 字节", "1 KB", "1,025 字节", "256 KB", "1 MB", "1,536 MB", "1 GB", "5,120 GB"]);
    }
}
