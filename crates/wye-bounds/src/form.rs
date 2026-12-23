//! 一笔账：`固定的部分 + Σ 系数 × 某个变量里那段文字的长度`。
//!
//! 单位是“粒”，一步等于 [`wye_core::cost::GRAIN`] 粒（扫一个字节正好一粒，这样不用分数）。
//!
//! 为什么账里要留着“某段文字的长度”不马上换成数字：一个 256K 的文件最多有 256K 行，每行最长也是 256K，
//! 但它们加起来还是只有 256K。逐行处理的账如果一上来就按“行数 × 最长的行”算，会比实际大出几十万倍。
//! 留着长度，等出了循环再换成“整个文件的长度”，算出来才是真的上界（见 `bounds.rs` 里 for 的那一段）。
//!
//! 所有运算都是饱和的：大到装不下就停在最大值，最后被当作“算不出来”拒掉，不会绕回一个小数字。

use std::collections::BTreeMap;

use wye_core::ir::LocalId;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Cost {
    pub fixed: u128,
    /// 变量编号 → 系数。系数都大于 0。
    pub per: BTreeMap<LocalId, u128>,
}

impl Cost {
    pub fn fixed(n: u128) -> Cost {
        Cost { fixed: n, per: BTreeMap::new() }
    }

    pub fn add_fixed(&mut self, n: u128) {
        self.fixed = self.fixed.saturating_add(n);
    }

    pub fn add_per(&mut self, v: LocalId, c: u128) {
        if c > 0 {
            let slot = self.per.entry(v).or_insert(0);
            *slot = slot.saturating_add(c);
        }
    }

    /// 先做这一笔，再做那一笔。
    pub fn add(&mut self, other: &Cost) {
        self.add_fixed(other.fixed);
        for (v, c) in &other.per {
            self.add_per(*v, *c);
        }
    }

    /// 两条路走其中一条：每一项都取大的，得到的不小于任何一条。
    pub fn max(mut self, other: Cost) -> Cost {
        self.fixed = self.fixed.max(other.fixed);
        for (v, c) in other.per {
            let slot = self.per.entry(v).or_insert(0);
            *slot = (*slot).max(c);
        }
        self
    }

    /// 同样的事做 n 遍。
    pub fn times(&self, n: u128) -> Cost {
        Cost { fixed: self.fixed.saturating_mul(n), per: self.per.iter().filter(|(_, c)| c.saturating_mul(n) > 0).map(|(v, c)| (*v, c.saturating_mul(n))).collect() }
    }

    /// 把 `v` 那一项拿走，给出它的系数。
    pub fn take(&mut self, v: LocalId) -> u128 {
        self.per.remove(&v).unwrap_or(0)
    }

    /// 这些变量出了作用域：它们的长度换成各自的上限，并进固定的部分。
    pub fn settle(&mut self, gone: &[LocalId], longest: &[u64]) {
        for v in gone {
            let c = self.take(*v);
            let max = longest.get(*v as usize).copied().unwrap_or(u64::MAX);
            self.add_fixed(c.saturating_mul(u128::from(max)));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cost(fixed: u128, per: &[(LocalId, u128)]) -> Cost {
        Cost { fixed, per: per.iter().copied().collect() }
    }

    #[test]
    fn sums_and_maxima_never_come_out_smaller() {
        let (a, b) = (cost(10, &[(1, 2), (2, 5)]), cost(7, &[(2, 9), (3, 1)]));
        let mut sum = a.clone();
        sum.add(&b);
        assert_eq!(sum, cost(17, &[(1, 2), (2, 14), (3, 1)]));
        assert_eq!(a.clone().max(b.clone()), cost(10, &[(1, 2), (2, 9), (3, 1)]));
        assert_eq!(a.times(3), cost(30, &[(1, 6), (2, 15)]));
        assert_eq!(a.times(0), cost(0, &[]));
        let mut c = a.clone();
        assert_eq!((c.take(2), c.take(9)), (5, 0));
        assert_eq!(c, cost(10, &[(1, 2)]));
        // 出了作用域的变量按它的上限算进固定的部分；没登记过上限的按最大算。
        let mut d = cost(1, &[(0, 2), (1, 3), (7, 1)]);
        d.settle(&[0, 1], &[100, 1000]);
        assert_eq!(d, cost(1 + 200 + 3000, &[(7, 1)]));
        d.settle(&[7], &[]);
        assert_eq!(d, cost(3201 + u128::from(u64::MAX), &[]));
    }

    #[test]
    fn too_big_stays_too_big() {
        let huge = cost(u128::MAX - 1, &[(1, u128::MAX)]);
        let mut sum = huge.clone();
        sum.add(&huge);
        assert_eq!(sum, cost(u128::MAX, &[(1, u128::MAX)]));
        assert_eq!(huge.times(5), cost(u128::MAX, &[(1, u128::MAX)]));
        let mut settled = huge;
        settled.settle(&[1], &[2]);
        assert_eq!(settled.fixed, u128::MAX);
    }
}
