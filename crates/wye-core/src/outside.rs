//! 公理写成给人看的话：卡片和可信基清单上印的就是它。
//!
//! 文字由这里的固定代码从核心表示生成，不从源程序里抄：人看到的，就是核对和执行时用的那一份。

use crate::ir::{FnContract, Need, Program, Rel};

/// 一条公理，写成几段话。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Written {
    pub name: String,
    /// `名字(参数: 类型 max N, …) -> 类型`，交出来的值里有文字的话后面还有 ` max N`
    pub head: String,
    /// 对参数的要求，一条一句。核对过：每一处调用给的参数都满足。
    pub requires: Vec<String>,
    /// 对结果的保证，一条一句。**没有核对**：是信着的。
    pub ensures: Vec<String>,
    /// 调用一次记多少步。也是信着的。
    pub steps: u64,
    /// 交出来的值里有文字的话，每一段最长多少字节。信着的，执行的时候每次都量。
    pub text: Option<u64>,
}

impl Written {
    /// 一行话：`crc(data: Str max 4K) -> Int，保证 result >= 0，每次调用记 200 步`。
    pub fn line(&self) -> String {
        let mut out = self.head.clone();
        if !self.requires.is_empty() {
            out += &format!("，要求 {}", self.requires.join(" && "));
        }
        if !self.ensures.is_empty() {
            out += &format!("，保证 {}", self.ensures.join(" && "));
        }
        out + &format!("，每次调用记 {} 步", self.steps)
    }
}

/// 程序用到的公理，按它们在程序里排的先后。
pub fn written(p: &Program) -> Vec<Written> {
    let starts = p.starts().unwrap_or_default();
    let mut out = Vec::new();
    for (k, f) in p.axioms() {
        let Some(outside) = f.outside else { continue };
        let start = starts.get(k).copied().unwrap_or(0) as usize;
        // 参数的名字：写程序的人起的。没有的话（不该有）叫 p0、p1。
        let names: Vec<String> = (0..f.params as usize).map(|i| p.locals.get(start + i).map_or_else(|| format!("p{i}"), |l| l.name.clone())).collect();
        let empty = FnContract { needs: Vec::new(), ensures: None, relations: Vec::new(), promises: Vec::new() };
        let c = f.contract.as_ref().unwrap_or(&empty);
        let mut params = Vec::new();
        let mut requires = Vec::new();
        for (i, name) in names.iter().enumerate() {
            let ty = p.locals.get(start + i).map_or_else(|| "?".to_string(), |l| l.ty.to_string());
            match c.needs.get(i) {
                Some(Need::Max(max)) => params.push(format!("{name}: {ty} max {}", amount(*max))),
                Some(Need::Within(lo, hi)) => {
                    params.push(format!("{name}: {ty}"));
                    requires.extend(range(name, *lo, *hi));
                }
                _ => params.push(format!("{name}: {ty}")),
            }
        }
        requires.extend(c.relations.iter().map(|rel| relation(rel, &names)));
        let mut ensures: Vec<String> = c.ensures.iter().filter_map(|promise| range("result", promise.lo, promise.hi)).collect();
        ensures.extend(c.promises.iter().map(|rel| relation(rel, &names)));
        let text = outside.max.map_or(String::new(), |max| format!(" max {}", amount(max)));
        out.push(Written { name: f.name.clone(), head: format!("{}({}) -> {}{text}", f.name, params.join(", "), f.ret), requires, ensures, steps: outside.steps, text: outside.max });
    }
    out
}

/// 字节数照源程序里的写法：整 K、整 M 的写成 4K、2M。
fn amount(n: u64) -> String {
    match [(1u64 << 20, "M"), (1 << 10, "K")].iter().find(|(unit, _)| n >= *unit && n % unit == 0) {
        Some((unit, name)) => format!("{}{name}", n / unit),
        None => n.to_string(),
    }
}

/// “`name` 在这个范围里”写成程序里的条件。什么都没限制就没有话可说。
fn range(name: &str, lo: i64, hi: i64) -> Option<String> {
    match (lo, hi) {
        (i64::MIN, i64::MAX) => None,
        (i64::MIN, hi) => Some(format!("{name} <= {hi}")),
        (lo, i64::MAX) => Some(format!("{name} >= {lo}")),
        (lo, hi) if lo == hi => Some(format!("{name} == {lo}")),
        (lo, hi) => Some(format!("{name} >= {lo} && {name} <= {hi}")),
    }
}

/// 一条关系 `Σ 系数 × 名字 + 常数 ≤ 0` 写成“正的放左边、负的放右边”。
fn relation(rel: &Rel, names: &[String]) -> String {
    let mut terms: Vec<(&str, i128)> = rel.terms.iter().map(|(i, c)| (names.get(*i as usize).map_or("?", String::as_str), i128::from(*c))).collect();
    if rel.result != 0 {
        terms.push(("result", i128::from(rel.result)));
    }
    let k = i128::from(rel.constant);
    let side = |positive: bool| {
        let mut parts: Vec<String> = terms.iter().filter(|(_, c)| (*c > 0) == positive).map(|(name, c)| if c.unsigned_abs() == 1 { (*name).to_string() } else { format!("{} * {name}", c.unsigned_abs()) }).collect();
        if k != 0 && (k > 0) == positive {
            parts.push(k.unsigned_abs().to_string());
        }
        if parts.is_empty() {
            "0".to_string()
        } else {
            parts.join(" + ")
        }
    };
    format!("{} <= {}", side(true), side(false))
}
