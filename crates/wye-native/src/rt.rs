//! 处理文字的那几段机器码：比较、找、去掉两头的空白、读成整数、一段一段地切。
//!
//! 每个探针的机器码后面都带着这一份。它们是手写的，没有谁核对过——对不对，靠和解释器比（`tests/same.rs`）。
//! 约定：参数放在寄存器里，结果在 Rax（有的还有 Rdx）；Rax、Rcx、Rdx、Rsi、Rdi、R8–R11 都可能被改掉，
//! 各段自己另外说明保住了哪几个。它们只读给它的那几段文字，读之前都比过长度。

use crate::asm::{at, at2, Alu, Asm, Cc, Label, Reg::*};

/// 一串值走到哪里了，占 8 个字：前 5 个就是那串值本身（见 [`crate::lower::SEQ`]），后面是走的时候用的。
pub const WALK: u64 = 8;
/// 走完了没有。
const DONE: i32 = 40;
/// 刚切出来的那一段：地址、字节数。
pub const PIECE: u64 = 6;
const PIECE_PTR: i32 = 48;
const PIECE_LEN: i32 = 56;
/// 一串值的五个字：怎么切（0 按行，1 按分隔符）、剩下的文字、分隔符。
const KIND: i32 = 0;
const REST_PTR: i32 = 8;
const REST_LEN: i32 = 16;
const SEP_PTR: i32 = 24;
const SEP_LEN: i32 = 32;

pub struct Rt {
    /// 两段文字一样不一样。Rsi、Rdx 是一段，Rdi、Rcx 是另一段；Rax 是 1 或 0。
    pub eq: Label,
    /// 同上，不分大小写（只管英文字母）。
    pub nocase: Label,
    /// Rsi、Rdx 那一段是不是以 Rdi、Rcx 那一段开头。
    pub starts: Label,
    pub ends: Label,
    /// Rdi、Rcx 那一段在 Rsi、Rdx 那一段里头一次出现在第几个字节，没有是 -1。空的在第 0 个。
    /// 四个参数都原样留着。
    pub find: Label,
    /// 去掉 Rsi、Rdx 那一段两头的空白：新的地址在 Rax，字节数在 Rdx。
    pub trim: Label,
    /// 把 Rsi、Rdx 那一段读成整数：Rax 是读没读成，Rdx 是读出来的数。
    pub parse: Label,
    /// 切下一段。Rdi 指着走到哪里了的那 8 个字；Rax 是还有没有，有的话那一段写在第 6、7 个字里。Rdi 原样留着。
    pub next: Label,
    /// 跳过 Rsi 段，切出后面那一段。别的同 `next`。
    pub nth: Label,
    /// 把一串值收进数组。Rdi 同 `next`，Rsi 是最多收几个，Rdx 指着放成员的地方，Rcx 是那里放得下几个。
    /// Rax 是收没收全，Rdx 是收了几个。
    pub collect: Label,
}

impl Rt {
    pub fn new(a: &mut Asm) -> Rt {
        Rt { eq: a.label(), nocase: a.label(), starts: a.label(), ends: a.label(), find: a.label(), trim: a.label(), parse: a.label(), next: a.label(), nth: a.label(), collect: a.label() }
    }

    pub fn emit(&self, a: &mut Asm) {
        self.same(a, self.eq, false);
        self.same(a, self.nocase, true);
        self.edges(a);
        self.find(a);
        self.trim(a);
        self.parse(a);
        self.next(a);
        self.nth(a);
        self.collect(a);
    }

    fn same(&self, a: &mut Asm, entry: Label, fold: bool) {
        let (no, yes) = (a.label(), a.label());
        a.bind(entry);
        a.alu(Alu::Cmp, Rdx, Rcx);
        a.jcc(Cc::Ne, no);
        a.test(Rcx, Rcx);
        a.jcc(Cc::E, yes);
        let again = a.here();
        a.loadb(Rax, at(Rsi, 0));
        a.loadb(R8, at(Rdi, 0));
        if fold {
            // 大写的英文字母换成小写的再比。
            for r in [Rax, R8] {
                let keep = a.label();
                a.lea(R9, at(r, -i32::from(b'A')));
                a.alui(Alu::Cmp, R9, 25);
                a.jcc(Cc::A, keep);
                a.alui(Alu::Or, r, 0x20);
                a.bind(keep);
            }
        }
        a.alu(Alu::Cmp, Rax, R8);
        a.jcc(Cc::Ne, no);
        a.alui(Alu::Add, Rsi, 1);
        a.alui(Alu::Add, Rdi, 1);
        a.alui(Alu::Sub, Rcx, 1);
        a.jcc(Cc::Ne, again);
        a.bind(yes);
        a.movi(Rax, 1);
        a.ret();
        a.bind(no);
        a.movi(Rax, 0);
        a.ret();
    }

    fn edges(&self, a: &mut Asm) {
        let no = a.label();
        // 开头：比它短就不是；不然只比前面那么长的一截。
        a.bind(self.starts);
        a.alu(Alu::Cmp, Rcx, Rdx);
        a.jcc(Cc::A, no);
        a.mov(Rdx, Rcx);
        a.jmp(self.eq);
        // 结尾：比后面那么长的一截。
        a.bind(self.ends);
        a.alu(Alu::Cmp, Rcx, Rdx);
        a.jcc(Cc::A, no);
        a.alu(Alu::Add, Rsi, Rdx);
        a.alu(Alu::Sub, Rsi, Rcx);
        a.mov(Rdx, Rcx);
        a.jmp(self.eq);
        a.bind(no);
        a.movi(Rax, 0);
        a.ret();
    }

    /// 一个位置一个位置地试。最坏是两段长度相乘那么多次比较；探针的文字有上限，要找的那一段通常只有几个字节。
    fn find(&self, a: &mut Asm) {
        let (next, found, none) = (a.label(), a.label(), a.label());
        a.bind(self.find);
        a.alu(Alu::Cmp, Rcx, Rdx);
        a.jcc(Cc::A, none);
        // R8：最后一个还放得下的位置。
        a.mov(R8, Rdx);
        a.alu(Alu::Sub, R8, Rcx);
        a.movi(Rax, 0);
        let outer = a.here();
        a.alu(Alu::Cmp, Rax, R8);
        a.jcc(Cc::A, none);
        a.movi(R9, 0);
        let inner = a.here();
        a.alu(Alu::Cmp, R9, Rcx);
        a.jcc(Cc::Ae, found);
        a.lea(R10, at2(Rsi, Rax, 0));
        a.loadb(R10, at2(R10, R9, 0));
        a.loadb(R11, at2(Rdi, R9, 0));
        a.alu(Alu::Cmp, R10, R11);
        a.jcc(Cc::Ne, next);
        a.alui(Alu::Add, R9, 1);
        a.jmp(inner);
        a.bind(next);
        a.alui(Alu::Add, Rax, 1);
        a.jmp(outer);
        a.bind(found);
        a.ret();
        a.bind(none);
        a.movi(Rax, -1);
        a.ret();
    }

    /// 空白照 Unicode 的定义（和 Rust 的 `str::trim` 一样）：
    /// 一个字节的 U+0009–000D、U+0020；两个字节的 U+0085、U+00A0（C2 85、C2 A0）；
    /// 三个字节的 U+1680（E1 9A 80）、U+2000–200A、U+2028、U+2029、U+202F（E2 80 xx）、U+205F（E2 81 9F）、U+3000（E3 80 80）。
    ///
    /// 从后往前认的时候靠的是：这几种写法的头一个字节（C2、E1、E2、E3）都不会出现在别的字的中间。
    fn trim(&self, a: &mut Asm) {
        let (front, tail, done) = (a.label(), a.label(), a.label());
        let (adv1, adv2, adv3) = (a.label(), a.label(), a.label());
        let (c2, e1, e2, e2b, e3) = (a.label(), a.label(), a.label(), a.label(), a.label());
        let is = |a: &mut Asm, r, byte: u8, then| {
            a.alui(Alu::Cmp, r, i32::from(byte));
            a.jcc(Cc::E, then);
        };
        let is_not = |a: &mut Asm, r, byte: u8, then| {
            a.alui(Alu::Cmp, r, i32::from(byte));
            a.jcc(Cc::Ne, then);
        };
        // `r` 在 `low` 到 `high` 之间（两头都含）就去 `then`。会改 R9。
        let within = |a: &mut Asm, r, low: u8, high: u8, then| {
            a.lea(R9, at(r, -i32::from(low)));
            a.alui(Alu::Cmp, R9, i32::from(high - low));
            a.jcc(Cc::Be, then);
        };
        // 剩下的不到 `n` 个字节就去 `then`。
        let shorter = |a: &mut Asm, n: i32, then| {
            a.alui(Alu::Cmp, Rdx, n);
            a.jcc(Cc::B, then);
        };

        a.bind(self.trim);
        // 前面。
        a.bind(front);
        a.test(Rdx, Rdx);
        a.jcc(Cc::E, done);
        a.loadb(Rax, at(Rsi, 0));
        within(a, Rax, 0x09, 0x0D, adv1);
        is(a, Rax, 0x20, adv1);
        is(a, Rax, 0xC2, c2);
        is(a, Rax, 0xE1, e1);
        is(a, Rax, 0xE2, e2);
        is(a, Rax, 0xE3, e3);
        a.jmp(tail);
        a.bind(c2);
        shorter(a, 2, tail);
        a.loadb(Rcx, at(Rsi, 1));
        is(a, Rcx, 0x85, adv2);
        is(a, Rcx, 0xA0, adv2);
        a.jmp(tail);
        a.bind(e1);
        shorter(a, 3, tail);
        a.loadb(Rcx, at(Rsi, 1));
        is_not(a, Rcx, 0x9A, tail);
        a.loadb(Rcx, at(Rsi, 2));
        is(a, Rcx, 0x80, adv3);
        a.jmp(tail);
        a.bind(e2);
        shorter(a, 3, tail);
        a.loadb(Rcx, at(Rsi, 1));
        a.loadb(R8, at(Rsi, 2));
        is_not(a, Rcx, 0x80, e2b);
        within(a, R8, 0x80, 0x8A, adv3);
        is(a, R8, 0xA8, adv3);
        is(a, R8, 0xA9, adv3);
        is(a, R8, 0xAF, adv3);
        a.jmp(tail);
        a.bind(e2b);
        is_not(a, Rcx, 0x81, tail);
        is(a, R8, 0x9F, adv3);
        a.jmp(tail);
        a.bind(e3);
        shorter(a, 3, tail);
        a.loadb(Rcx, at(Rsi, 1));
        is_not(a, Rcx, 0x80, tail);
        a.loadb(Rcx, at(Rsi, 2));
        is(a, Rcx, 0x80, adv3);
        a.jmp(tail);
        for (entry, n) in [(adv1, 1), (adv2, 2), (adv3, 3)] {
            a.bind(entry);
            a.alui(Alu::Add, Rsi, n);
            a.alui(Alu::Sub, Rdx, n);
            a.jmp(front);
        }

        // 后面。Rax 是最后一个字节，Rcx 是倒数第二个，R8 是倒数第三个。
        let (cut1, cut2, cut3) = (a.label(), a.label(), a.label());
        let (three, t_e2, t_e2b, t_e3) = (a.label(), a.label(), a.label(), a.label());
        a.bind(tail);
        a.test(Rdx, Rdx);
        a.jcc(Cc::E, done);
        a.loadb(Rax, at2(Rsi, Rdx, -1));
        within(a, Rax, 0x09, 0x0D, cut1);
        is(a, Rax, 0x20, cut1);
        shorter(a, 2, done);
        a.loadb(Rcx, at2(Rsi, Rdx, -2));
        is_not(a, Rcx, 0xC2, three);
        is(a, Rax, 0x85, cut2);
        is(a, Rax, 0xA0, cut2);
        a.jmp(done);
        a.bind(three);
        shorter(a, 3, done);
        a.loadb(R8, at2(Rsi, Rdx, -3));
        is_not(a, R8, 0xE1, t_e2);
        is_not(a, Rcx, 0x9A, done);
        is(a, Rax, 0x80, cut3);
        a.jmp(done);
        a.bind(t_e2);
        is_not(a, R8, 0xE2, t_e3);
        is_not(a, Rcx, 0x80, t_e2b);
        within(a, Rax, 0x80, 0x8A, cut3);
        is(a, Rax, 0xA8, cut3);
        is(a, Rax, 0xA9, cut3);
        is(a, Rax, 0xAF, cut3);
        a.jmp(done);
        a.bind(t_e2b);
        is_not(a, Rcx, 0x81, done);
        is(a, Rax, 0x9F, cut3);
        a.jmp(done);
        a.bind(t_e3);
        is_not(a, R8, 0xE3, done);
        is_not(a, Rcx, 0x80, done);
        is(a, Rax, 0x80, cut3);
        a.jmp(done);
        for (entry, n) in [(cut1, 1), (cut2, 2), (cut3, 3)] {
            a.bind(entry);
            a.alui(Alu::Sub, Rdx, n);
            a.jmp(tail);
        }
        a.bind(done);
        a.mov(Rax, Rsi);
        a.ret();
    }

    /// 和 Rust 的 `str::parse::<i64>` 一样：前面可以有一个 `+` 或 `-`，后面至少一个数字、只能是数字；装不下不算数。
    /// 一路按负数累加：最小的那个整数比最大的多一个，这样它也读得进来。
    fn parse(&self, a: &mut Asm) {
        let (digits, skip, bad, keep) = (a.label(), a.label(), a.label(), a.label());
        a.bind(self.parse);
        a.test(Rdx, Rdx);
        a.jcc(Cc::E, bad);
        // R8：是不是负数。
        a.movi(R8, 0);
        a.loadb(Rax, at(Rsi, 0));
        a.alui(Alu::Cmp, Rax, i32::from(b'+'));
        a.jcc(Cc::E, skip);
        a.alui(Alu::Cmp, Rax, i32::from(b'-'));
        a.jcc(Cc::Ne, digits);
        a.movi(R8, 1);
        a.bind(skip);
        a.alui(Alu::Add, Rsi, 1);
        a.alui(Alu::Sub, Rdx, 1);
        a.jcc(Cc::E, bad);
        a.bind(digits);
        a.movi(Rcx, 0);
        let again = a.here();
        a.loadb(Rax, at(Rsi, 0));
        a.alui(Alu::Sub, Rax, i32::from(b'0'));
        a.alui(Alu::Cmp, Rax, 9);
        a.jcc(Cc::A, bad);
        a.imuli(Rcx, Rcx, 10);
        a.jcc(Cc::O, bad);
        a.alu(Alu::Sub, Rcx, Rax);
        a.jcc(Cc::O, bad);
        a.alui(Alu::Add, Rsi, 1);
        a.alui(Alu::Sub, Rdx, 1);
        a.jcc(Cc::Ne, again);
        a.test(R8, R8);
        a.jcc(Cc::Ne, keep);
        a.neg(Rcx);
        a.jcc(Cc::O, bad);
        a.bind(keep);
        a.mov(Rdx, Rcx);
        a.movi(Rax, 1);
        a.ret();
        a.bind(bad);
        a.movi(Rax, 0);
        a.movi(Rdx, 0);
        a.ret();
    }

    /// 和解释器的切法一样（`chitin-run` 的 `value.rs`）：
    /// 按行切，一行都没有的文字是零行，最后一个换行后面不再算一行，`\r\n` 的 `\r` 不算在行里；
    /// 按分隔符切，空的分隔符不切，找不到分隔符时剩下的整段是最后一段。
    fn next(&self, a: &mut Asm) {
        let (split, last, none, found, plain) = (a.label(), a.label(), a.label(), a.label(), a.label());
        a.bind(self.next);
        a.alui_m(Alu::Cmp, at(Rdi, DONE), 0);
        a.jcc(Cc::Ne, none);
        a.load(Rsi, at(Rdi, REST_PTR));
        a.load(Rdx, at(Rdi, REST_LEN));
        a.alui_m(Alu::Cmp, at(Rdi, KIND), 0);
        a.jcc(Cc::Ne, split);
        // 按行。
        a.test(Rdx, Rdx);
        a.jcc(Cc::E, none);
        a.movi(R8, 0);
        let scan = a.here();
        a.alu(Alu::Cmp, R8, Rdx);
        a.jcc(Cc::Ae, last);
        a.loadb(Rax, at2(Rsi, R8, 0));
        a.alui(Alu::Cmp, Rax, i32::from(b'\n'));
        a.jcc(Cc::E, found);
        a.alui(Alu::Add, R8, 1);
        a.jmp(scan);
        a.bind(found);
        // R8 是换行在第几个字节。换行前面紧挨着 `\r` 的话，这一行少算一个字节。
        a.store(at(Rdi, PIECE_PTR), Rsi);
        a.mov(R9, R8);
        a.test(R9, R9);
        a.jcc(Cc::E, plain);
        a.loadb(Rax, at2(Rsi, R8, -1));
        a.alui(Alu::Cmp, Rax, i32::from(b'\r'));
        a.jcc(Cc::Ne, plain);
        a.alui(Alu::Sub, R9, 1);
        a.bind(plain);
        a.store(at(Rdi, PIECE_LEN), R9);
        a.alui(Alu::Add, R8, 1);
        a.alu(Alu::Add, Rsi, R8);
        a.alu(Alu::Sub, Rdx, R8);
        a.store(at(Rdi, REST_PTR), Rsi);
        a.store(at(Rdi, REST_LEN), Rdx);
        a.movi(Rax, 1);
        a.ret();
        // 按分隔符。
        a.bind(split);
        a.load(Rcx, at(Rdi, SEP_LEN));
        a.test(Rcx, Rcx);
        a.jcc(Cc::E, last);
        a.push(Rdi);
        a.load(Rdi, at(Rdi, SEP_PTR));
        a.call(self.find);
        a.pop(Rdi);
        a.alui(Alu::Cmp, Rax, 0);
        a.jcc(Cc::L, last);
        // Rax 是分隔符在第几个字节：前面是这一段，跳过分隔符是剩下的。
        a.store(at(Rdi, PIECE_PTR), Rsi);
        a.store(at(Rdi, PIECE_LEN), Rax);
        a.alu(Alu::Add, Rax, Rcx);
        a.alu(Alu::Add, Rsi, Rax);
        a.alu(Alu::Sub, Rdx, Rax);
        a.store(at(Rdi, REST_PTR), Rsi);
        a.store(at(Rdi, REST_LEN), Rdx);
        a.movi(Rax, 1);
        a.ret();
        // 剩下的整段就是最后一段。
        a.bind(last);
        a.store(at(Rdi, PIECE_PTR), Rsi);
        a.store(at(Rdi, PIECE_LEN), Rdx);
        a.storei(at(Rdi, DONE), 1);
        a.movi(Rax, 1);
        a.ret();
        a.bind(none);
        a.movi(Rax, 0);
        a.ret();
    }

    fn nth(&self, a: &mut Asm) {
        let (have, gone, none) = (a.label(), a.label(), a.label());
        a.bind(self.nth);
        a.test(Rsi, Rsi);
        a.jcc(Cc::S, none);
        // 还要跳过几段，记在栈上。
        a.push(Rsi);
        let again = a.here();
        a.call(self.next);
        a.test(Rax, Rax);
        a.jcc(Cc::E, gone);
        a.load(Rcx, at(Rsp, 0));
        a.test(Rcx, Rcx);
        a.jcc(Cc::E, have);
        a.alui(Alu::Sub, Rcx, 1);
        a.store(at(Rsp, 0), Rcx);
        a.jmp(again);
        a.bind(have);
        a.pop(Rcx);
        a.movi(Rax, 1);
        a.ret();
        a.bind(gone);
        a.pop(Rcx);
        a.bind(none);
        a.movi(Rax, 0);
        a.ret();
    }

    /// 比说好的多，就是没收全：不悄悄只收前面几个。最多收几个另外拿放得下几个卡一道，写不到数组外面去。
    fn collect(&self, a: &mut Asm) {
        let (sane, capped, all, over) = (a.label(), a.label(), a.label(), a.label());
        a.bind(self.collect);
        a.test(Rsi, Rsi);
        a.jcc(Cc::Ns, sane);
        a.movi(Rsi, 0);
        a.bind(sane);
        a.alu(Alu::Cmp, Rsi, Rcx);
        a.jcc(Cc::Be, capped);
        a.mov(Rsi, Rcx);
        a.bind(capped);
        // 栈上三个字：收了几个、下一个成员放在哪里、最多收几个。
        a.push(Rsi);
        a.push(Rdx);
        a.push_zero();
        let again = a.here();
        a.call(self.next);
        a.test(Rax, Rax);
        a.jcc(Cc::E, all);
        a.load(Rcx, at(Rsp, 0));
        a.alu_m(Alu::Cmp, Rcx, at(Rsp, 16));
        a.jcc(Cc::E, over);
        a.load(Rdx, at(Rsp, 8));
        a.load(Rax, at(Rdi, PIECE_PTR));
        a.store(at(Rdx, 0), Rax);
        a.load(Rax, at(Rdi, PIECE_LEN));
        a.store(at(Rdx, 8), Rax);
        a.alui(Alu::Add, Rdx, 16);
        a.store(at(Rsp, 8), Rdx);
        a.alui(Alu::Add, Rcx, 1);
        a.store(at(Rsp, 0), Rcx);
        a.jmp(again);
        a.bind(all);
        a.pop(Rdx);
        a.alui(Alu::Add, Rsp, 16);
        a.movi(Rax, 1);
        a.ret();
        a.bind(over);
        a.pop(Rdx);
        a.alui(Alu::Add, Rsp, 16);
        a.movi(Rax, 0);
        a.ret();
    }
}
