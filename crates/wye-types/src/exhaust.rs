//! `match` 有没有把每种情况都写到；`let` 的模式是不是一定对得上。
//!
//! 做法是常见的那一种：把每一支的模式排成一行，一列一列地看。
//! 这一列的类型只有有限几种形状（`Bool`、`Option`、`Result`、`FsError`、元组、自己定义的类型），就每种形状各查一遍；
//! 是数字、文字这种列举不完的，就只有 `_` 和变量名能兜底。
//!
//! 这个问题最坏情况下很费时间，而输入可能是故意构造的，所以有两道上限：
//! 总步数（[`FUEL`]，整个程序里所有的模式合起来）和展开的层数（[`MAX_COLUMNS`]）。超了就报“太复杂”，不会一直算下去。

use wye_core::ir::Pat;
use wye_core::stdlib::Variant;
use wye_core::ty::Ty;

/// 模式太复杂，在上限之内查不完。
#[derive(Debug, PartialEq, Eq)]
pub struct TooComplex;

pub const FUEL: u32 = 200_000;
const MAX_COLUMNS: u32 = 200;

static WILD: Pat = Pat::Wild;

/// 一个值的最外层是什么形状。
#[derive(Clone, Copy, PartialEq)]
enum Ctor {
    Bool(bool),
    Variant(Variant),
    Tuple,
}

/// 这些模式（每支一个，都要对上类型是 `ty` 的值）有没有漏掉的情况。
/// 漏了就给出一个没人管的值的写法，比如 `Err(_)`；都写到了是 `None`。
/// `fuel` 是还剩多少步，由调用方拿着：一个程序里的所有模式共用一份。
pub fn missing(rows: &[&Pat], ty: &Ty, fuel: &mut u32) -> Result<Option<String>, TooComplex> {
    let matrix = rows.iter().map(|p| vec![*p]).collect();
    Ok(go(matrix, std::slice::from_ref(ty), fuel, 0)?.and_then(|mut w| w.pop()))
}

fn spend(fuel: &mut u32) -> Result<(), TooComplex> {
    *fuel = fuel.checked_sub(1).ok_or(TooComplex)?;
    Ok(())
}

/// `ty` 的全部形状和每种形状带的成员类型；列举不完的类型是 `None`。
fn ctors(ty: &Ty) -> Option<Vec<(Ctor, Vec<Ty>)>> {
    match ty {
        Ty::Bool => Some(vec![(Ctor::Bool(true), Vec::new()), (Ctor::Bool(false), Vec::new())]),
        Ty::Unit => Some(vec![(Ctor::Tuple, Vec::new())]),
        Ty::Tuple(items) => Some(vec![(Ctor::Tuple, items.clone())]),
        Ty::Option(_) | Ty::Result(..) | Ty::FsError | Ty::Def(_) => Some(Variant::of(ty).into_iter().filter_map(|v| Some((Ctor::Variant(v), v.fields(ty)?))).collect()),
        Ty::Int | Ty::Str | Ty::Never | Ty::Finding | Ty::Outcome | Ty::Change | Ty::Listener | Ty::Proc | Ty::Byte | Ty::Seq(_) | Ty::Array(..) | Ty::Param(_) => None,
    }
}

/// 漏掉的那个值写出来是什么样。自己定义的类型照源程序里的写法：`Token { kind: _, text: _ }`、`Lex::Word(_)`。
fn show(ctor: Ctor, args: &[String], ty: &Ty) -> String {
    match (ctor, ty) {
        (Ctor::Bool(b), _) => b.to_string(),
        (Ctor::Variant(Variant::Of(k)), Ty::Def(def)) => {
            let Some(v) = def.variants().get(k as usize) else { return "_".to_string() };
            if def.record() {
                let members: Vec<String> = v.names.iter().zip(args).map(|(name, arg)| format!("{name}: {arg}")).collect();
                format!("{} {{ {} }}", def.name(), members.join(", "))
            } else if args.is_empty() {
                format!("{}::{}", def.name(), v.name)
            } else {
                format!("{}::{}({})", def.name(), v.name, args.join(", "))
            }
        }
        (Ctor::Variant(v), _) if args.is_empty() => v.name().to_string(),
        (Ctor::Variant(v), _) => format!("{}({})", v.name(), args.join(", ")),
        (Ctor::Tuple, _) => format!("({})", args.join(", ")),
    }
}

/// `rows` 的每一行有 `tys.len()` 个模式。返回一组没被任何一行盖住的值（每列一个写法）。
fn go(rows: Vec<Vec<&Pat>>, tys: &[Ty], fuel: &mut u32, depth: u32) -> Result<Option<Vec<String>>, TooComplex> {
    if depth > MAX_COLUMNS {
        return Err(TooComplex);
    }
    let Some((ty, rest)) = tys.split_first() else {
        // 没有列了：还剩着行，说明有一行把前面的全对上了。
        return Ok(if rows.is_empty() { Some(Vec::new()) } else { None });
    };
    // 一行都没有：这些列取什么值都没人管。写成 `_`，报出来是 `Err(_)` 而不是某一个具体的错。
    if rows.is_empty() {
        return Ok(Some(vec!["_".to_string(); tys.len()]));
    }
    // 有一行全是 `_` 或变量名：它什么都能对上，不用再往下看。
    // 少了这一步，`(true, _, _, …) => …, _ => …` 这种很普通的写法也要把每一列的两种情况都展开一遍。
    for row in &rows {
        spend(fuel)?;
        if row.iter().all(|p| matches!(p, Pat::Wild | Pat::Bind(_))) {
            return Ok(None);
        }
    }

    // 第一列是“多选一”的行，拆成几行。
    let mut flat: Vec<Vec<&Pat>> = Vec::new();
    let mut todo = rows;
    todo.reverse();
    while let Some(row) = todo.pop() {
        spend(fuel)?;
        match row.first() {
            Some(Pat::Or(alts)) => {
                for alt in alts.iter().rev() {
                    let mut one = row.clone();
                    one[0] = alt;
                    todo.push(one);
                }
            }
            Some(_) => flat.push(row),
            None => {}
        }
    }

    let Some(shapes) = ctors(ty) else {
        // 列举不完的类型：写出来的具体值盖不住全部，只有 `_` 和变量名能兜底。
        let catch_all = flat.iter().filter(|r| matches!(r[0], Pat::Wild | Pat::Bind(_))).map(|r| r[1..].to_vec()).collect();
        return Ok(go(catch_all, rest, fuel, depth + 1)?.map(|w| std::iter::once("_".to_string()).chain(w).collect()));
    };
    for (ctor, fields) in shapes {
        let mut narrowed = Vec::new();
        for row in &flat {
            spend(fuel)?;
            let head: Vec<&Pat> = match (row[0], ctor) {
                (Pat::Wild | Pat::Bind(_), _) => vec![&WILD; fields.len()],
                (Pat::Bool(b), Ctor::Bool(c)) if *b == c => Vec::new(),
                (Pat::Variant(v, subs), Ctor::Variant(c)) if *v == c => subs.iter().collect(),
                (Pat::Tuple(subs), Ctor::Tuple) => subs.iter().collect(),
                _ => continue,
            };
            // 成员个数对不上不该发生（类型检查先拦住了）；真发生了就当这一行不存在，宁可多报漏。
            if head.len() == fields.len() {
                narrowed.push(head.into_iter().chain(row[1..].iter().copied()).collect());
            }
        }
        let inner: Vec<Ty> = fields.iter().chain(rest).cloned().collect();
        if let Some(mut found) = go(narrowed, &inner, fuel, depth + 1)? {
            let tail = found.split_off(fields.len());
            return Ok(Some(std::iter::once(show(ctor, &found, ty)).chain(tail).collect()));
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn missing(rows: &[&Pat], ty: &Ty) -> Result<Option<String>, TooComplex> {
        super::missing(rows, ty, &mut { FUEL })
    }
    fn some(p: Pat) -> Pat {
        Pat::Variant(Variant::Some, vec![p])
    }
    fn none() -> Pat {
        Pat::Variant(Variant::None, Vec::new())
    }
    fn ok(p: Pat) -> Pat {
        Pat::Variant(Variant::Ok, vec![p])
    }
    fn err(p: Pat) -> Pat {
        Pat::Variant(Variant::Err, vec![p])
    }
    fn gap(rows: &[Pat], ty: &Ty) -> Option<String> {
        missing(&rows.iter().collect::<Vec<_>>(), ty).unwrap()
    }

    #[test]
    fn finds_what_is_missing() {
        let opt = Ty::option(Ty::Int);
        assert_eq!(gap(&[some(Pat::Bind(0)), none()], &opt), None);
        assert_eq!(gap(&[some(Pat::Bind(0))], &opt).as_deref(), Some("None"));
        assert_eq!(gap(&[none()], &opt).as_deref(), Some("Some(_)"));
        assert_eq!(gap(&[some(Pat::Int(1)), none()], &opt).as_deref(), Some("Some(_)"), "one number does not cover all numbers");
        assert_eq!(gap(&[], &opt).as_deref(), Some("_"));
        assert_eq!(gap(&[Pat::Wild], &opt), None);

        let res = Ty::result(Ty::Str, Ty::FsError);
        let not_found = Pat::Variant(Variant::FsNotFound, Vec::new());
        assert_eq!(gap(&[ok(Pat::Bind(0)), err(not_found.clone()), err(Pat::Wild)], &res), None);
        assert_eq!(gap(&[ok(Pat::Bind(0)), err(not_found)], &res).as_deref(), Some("Err(FsError::Denied)"));
        assert_eq!(gap(&[ok(Pat::Bind(0))], &res).as_deref(), Some("Err(_)"));

        assert_eq!(gap(&[Pat::Bool(true)], &Ty::Bool).as_deref(), Some("false"));
        assert_eq!(gap(&[Pat::Bool(true), Pat::Bool(false)], &Ty::Bool), None);
        assert_eq!(gap(&[Pat::Or(vec![Pat::Bool(false), Pat::Bool(true)])], &Ty::Bool), None);
        assert_eq!(gap(&[Pat::Int(1), Pat::Or(vec![Pat::Int(2), Pat::Int(3)])], &Ty::Int).as_deref(), Some("_"));
        assert_eq!(gap(&[Pat::Int(1), Pat::Bind(0)], &Ty::Int), None);
        assert_eq!(gap(&[Pat::Str("a".into())], &Ty::Str).as_deref(), Some("_"));
        assert_eq!(gap(&[Pat::Tuple(Vec::new())], &Ty::Unit), None);
    }

    #[test]
    fn looks_inside_tuples_and_nested_variants() {
        let pair = Ty::Tuple(vec![Ty::Bool, Ty::option(Ty::Bool)]);
        let t = |a: Pat, b: Pat| Pat::Tuple(vec![a, b]);
        assert_eq!(gap(&[t(Pat::Bool(true), Pat::Wild), t(Pat::Bool(false), none())], &pair).as_deref(), Some("(false, Some(_))"));
        assert_eq!(gap(&[t(Pat::Bool(true), Pat::Wild), t(Pat::Wild, none()), t(Pat::Bool(false), some(Pat::Wild))], &pair), None);
        assert_eq!(gap(&[t(Pat::Wild, some(Pat::Bool(true))), t(Pat::Wild, none())], &pair).as_deref(), Some("(true, Some(false))"));
        let nested = Ty::option(Ty::option(Ty::Int));
        assert_eq!(gap(&[some(some(Pat::Wild)), none()], &nested).as_deref(), Some("Some(None)"));
    }

    /// 自己定义的类型：enum 的每种情况都要写到，struct 往成员里看；漏了的照源程序的写法说出来。
    #[test]
    fn defined_types_are_covered_variant_by_variant() {
        use wye_core::ty::{TypeDef, VariantDef};
        let token = Ty::def(TypeDef::new(0, "Token", true, vec![VariantDef { name: "Token".into(), fields: vec![Ty::Bool, Ty::Str], names: vec!["known".into(), "text".into()] }]).unwrap());
        let lex = Ty::def(
            TypeDef::new(1, "Lex", false, vec![
                VariantDef { name: "Word".into(), fields: vec![token.clone()], names: Vec::new() },
                VariantDef { name: "Pair".into(), fields: vec![Ty::Int, Ty::option(Ty::Int)], names: Vec::new() },
                VariantDef { name: "End".into(), fields: Vec::new(), names: Vec::new() },
            ])
            .unwrap(),
        );
        let of = |k: u32, subs: Vec<Pat>| Pat::Variant(Variant::Of(k), subs);
        // struct 只有一种情况：成员都兜住了就是写全了。
        assert_eq!(gap(&[of(0, vec![Pat::Wild, Pat::Bind(0)])], &token), None);
        assert_eq!(gap(&[of(0, vec![Pat::Bool(true), Pat::Wild])], &token).as_deref(), Some("Token { known: false, text: _ }"));
        assert_eq!(gap(&[of(0, vec![Pat::Wild, Pat::Str("x".into())])], &token).as_deref(), Some("Token { known: true, text: _ }"));
        // enum：漏了哪一种说哪一种。
        assert_eq!(gap(&[of(0, vec![Pat::Wild]), of(1, vec![Pat::Wild, Pat::Wild]), of(2, Vec::new())], &lex), None);
        assert_eq!(gap(&[of(0, vec![Pat::Wild]), of(1, vec![Pat::Wild, Pat::Wild])], &lex).as_deref(), Some("Lex::End"));
        assert_eq!(gap(&[of(0, vec![Pat::Wild]), of(2, Vec::new())], &lex).as_deref(), Some("Lex::Pair(_, _)"));
        assert_eq!(gap(&[of(0, vec![Pat::Wild]), of(1, vec![Pat::Wild, none()]), of(2, Vec::new())], &lex).as_deref(), Some("Lex::Pair(_, Some(_))"));
        assert_eq!(gap(&[of(0, vec![of(0, vec![Pat::Bool(false), Pat::Wild])]), of(1, vec![Pat::Wild, Pat::Wild]), of(2, Vec::new())], &lex).as_deref(), Some("Lex::Word(Token { known: true, text: _ })"));
        assert_eq!(gap(&[of(2, Vec::new()), Pat::Wild], &lex), None);
        assert_eq!(gap(&[], &lex).as_deref(), Some("_"));
    }

    /// 输入可能是故意构造的：不管多难，都要很快给出结论或者明说查不完。
    #[test]
    fn gives_up_instead_of_running_forever() {
        let started = std::time::Instant::now();
        let n = 40;
        let ty = Ty::Tuple(vec![Ty::Bool; n]);

        // 每一行只定住一列：漏掉的是“全是 false”。有一行兜底之后就写全了。
        let mut rows: Vec<Pat> = (0..n).map(|i| Pat::Tuple((0..n).map(|j| if i == j { Pat::Bool(true) } else { Pat::Wild }).collect())).collect();
        assert_eq!(missing(&rows.iter().collect::<Vec<_>>(), &ty).unwrap().map(|w| w.matches("false").count()), Some(n));
        rows.push(Pat::Wild);
        assert_eq!(missing(&rows.iter().collect::<Vec<_>>(), &ty), Ok(None));

        // 每一行随机定住三列（就是一道随机的 3-SAT）。这种题没有快的解法：答案是什么都行，但不能算个没完。
        let mut seed = 0x2545_F491_4F6C_DD1Du64;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let hard: Vec<Pat> = (0..400)
            .map(|_| {
                let mut cols = vec![Pat::Wild; n];
                for _ in 0..3 {
                    let at = (next() % n as u64) as usize;
                    cols[at] = Pat::Bool(next() % 2 == 0);
                }
                Pat::Tuple(cols)
            })
            .collect();
        let _ = missing(&hard.iter().collect::<Vec<_>>(), &ty);

        // 步数上限：三十万个选项，超过了 FUEL。
        let many: Vec<Pat> = (0..300).map(|i| Pat::Or(vec![Pat::Int(i); 1_000])).collect();
        assert_eq!(missing(&many.iter().collect::<Vec<_>>(), &Ty::Int), Err(TooComplex));

        // 层数上限：套了 300 层，超过了 MAX_COLUMNS。
        let (mut deep_ty, mut deep_pat) = (Ty::Bool, Pat::Bool(true));
        for _ in 0..300 {
            deep_ty = Ty::option(deep_ty);
            deep_pat = some(deep_pat);
        }
        assert_eq!(missing(&[&deep_pat], &deep_ty), Err(TooComplex));
        assert!(started.elapsed().as_secs() < 5, "{:?}", started.elapsed());
    }
}
