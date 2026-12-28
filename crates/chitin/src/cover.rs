//! 一组模式有没有把每种情况都盖住。
//!
//! 几丁只要一个“是”或“不是”，不用说漏了什么，所以比前端的那份（`wye-types/src/exhaust.rs`）短。
//! 办法：一列一列地看。这一列的类型只有有限几种形状，就每种形状各查一遍；列举不完的（数字、文字），只有兜底的那几行算数。
//!
//! 最坏情况下很费时间，而包可能是故意构造的：`fuel` 是整个程序一共能花多少步，花完了就当没盖住，拒掉。

use wye_core::ir::Pat;
use wye_core::stdlib::Variant;
use wye_core::ty::Ty;

/// 比前端的上限（二十万步）宽：两边数步子的地方不完全一样，前端放行的这里要查得完。
pub const FUEL: u64 = 1_000_000;

/// 展开的层数。和前端一样。
const MAX_COLUMNS: usize = 200;

static WILD: Pat = Pat::Wild;

/// 查不完：步数用光了，或者层数太多。
pub struct TooHard;

/// 类型是 `ty` 的每一个值，是不是都对得上 `rows` 里的某一个模式。
pub fn covers(rows: &[&Pat], ty: &Ty, fuel: &mut u64) -> Result<bool, TooHard> {
    go(rows.iter().map(|p| vec![*p]).collect(), vec![ty.clone()], fuel, 0)
}

fn catches_all(p: &Pat) -> bool {
    matches!(p, Pat::Wild | Pat::Bind(_))
}

/// 每一行有 `tys.len()` 个模式。为了好从头上拿，行和 `tys` 都是倒着放的：最后一个是第一列。
fn go(rows: Vec<Vec<&Pat>>, mut tys: Vec<Ty>, fuel: &mut u64, depth: usize) -> Result<bool, TooHard> {
    let work = 1 + rows.iter().map(|r| r.len() as u64).sum::<u64>();
    *fuel = fuel.checked_sub(work).ok_or(TooHard)?;
    if depth > MAX_COLUMNS {
        return Err(TooHard);
    }
    if rows.is_empty() {
        return Ok(false);
    }
    // 有一行什么都能对上，就不用往下看了。没有列的时候，剩下的行都是这样。
    if rows.iter().any(|r| r.iter().all(|p| catches_all(p))) {
        return Ok(true);
    }
    let Some(ty) = tys.pop() else { return Ok(true) };

    // 第一列是“多选一”的，拆成几行。
    let (mut flat, mut todo) = (Vec::new(), rows);
    while let Some(mut row) = todo.pop() {
        *fuel = fuel.checked_sub(row.len() as u64).ok_or(TooHard)?;
        match row.pop() {
            Some(Pat::Or(alts)) => todo.extend(alts.iter().map(|alt| {
                let mut one = row.clone();
                one.push(alt);
                one
            })),
            Some(first) => flat.push((first, row)),
            None => {}
        }
    }

    // 这个类型的每一种形状，和它带的成员的类型。
    let shapes: Vec<(Option<Pat>, Vec<Ty>)> = match &ty {
        Ty::Bool => vec![(Some(Pat::Bool(false)), Vec::new()), (Some(Pat::Bool(true)), Vec::new())],
        Ty::Unit => vec![(Some(Pat::Tuple(Vec::new())), Vec::new())],
        Ty::Tuple(items) => vec![(Some(Pat::Tuple(Vec::new())), items.clone())],
        Ty::Option(_) | Ty::Result(..) | Ty::FsError | Ty::Def(_) => Variant::of(&ty).into_iter().filter_map(|v| Some((Some(Pat::Variant(v, Vec::new())), v.fields(&ty)?))).collect(),
        // 列举不完：只有兜底的行算数。
        Ty::Int | Ty::Str | Ty::Never | Ty::Finding | Ty::Outcome | Ty::Change | Ty::Listener | Ty::Proc | Ty::Byte | Ty::Seq(_) | Ty::Array(..) | Ty::Param(_) => vec![(None, Vec::new())],
    };
    for (shape, fields) in shapes {
        let mut narrowed = Vec::new();
        for (first, rest) in &flat {
            let subs: Vec<&Pat> = match (first, &shape) {
                (p, _) if catches_all(p) => vec![&WILD; fields.len()],
                (Pat::Bool(a), Some(Pat::Bool(b))) if a == b => Vec::new(),
                (Pat::Tuple(subs), Some(Pat::Tuple(_))) => subs.iter().collect(),
                (Pat::Variant(v, subs), Some(Pat::Variant(w, _))) if v == w => subs.iter().collect(),
                _ => continue,
            };
            // 成员个数对不上：类型那边会拒，这里当这一行不存在。
            if subs.len() == fields.len() {
                narrowed.push(rest.iter().copied().chain(subs.into_iter().rev()).collect());
            }
        }
        let inner = tys.iter().chain(fields.iter().rev()).cloned().collect();
        if !go(narrowed, inner, fuel, depth + 1)? {
            return Ok(false);
        }
    }
    Ok(true)
}
