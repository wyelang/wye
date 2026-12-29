//! x86-64 的机器码，一条一条写出来。只有这个后端用得到的那几十种写法，别的没有。
//!
//! 运算全是 64 位的。内存操作数只有一种写法：`[基址 + 变址 + 32 位偏移]`，偏移总是写满四个字节——
//! 长一点，换来的是每种指令只有一种编码，读十六进制的时候好对。

/// 寄存器。编号就是机器码里的编号。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reg {
    Rax,
    Rcx,
    Rdx,
    Rbx,
    Rsp,
    Rbp,
    Rsi,
    Rdi,
    R8,
    R9,
    R10,
    R11,
}

impl Reg {
    fn n(self) -> u8 {
        self as u8
    }
}

/// 内存里的一个位置：`[base + index + disp]`。
#[derive(Clone, Copy, Debug)]
pub struct Mem {
    pub base: Reg,
    /// 不能是 `Rsp`（机器码里写不出来）。
    pub index: Option<Reg>,
    pub disp: i32,
}

pub fn at(base: Reg, disp: i32) -> Mem {
    Mem { base, index: None, disp }
}

pub fn at2(base: Reg, index: Reg, disp: i32) -> Mem {
    Mem { base, index: Some(index), disp }
}

/// 两个操作数的算术：`dst = dst 运算 src`；`Cmp` 只比、不改。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Alu {
    Add = 0x00,
    Or = 0x08,
    /// 加，再加上上一次加法进上来的那一位：两个字拼成的大数，高的那个字这样加。
    Adc = 0x10,
    And = 0x20,
    Sub = 0x28,
    Xor = 0x30,
    Cmp = 0x38,
}

/// 条件。`A`、`B` 那一组把两边当无符号的数比，`G`、`L` 那一组当有符号的。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cc {
    /// 溢出了。
    O = 0,
    B = 2,
    Ae = 3,
    E = 4,
    Ne = 5,
    Be = 6,
    A = 7,
    /// 是负的。
    S = 8,
    Ns = 9,
    L = 12,
    Ge = 13,
    Le = 14,
    G = 15,
}

/// 代码里的一个位置，可以先用、后定。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Label(u32);

#[derive(Default)]
pub struct Asm {
    code: Vec<u8>,
    /// 每个记号定在第几个字节上。
    labels: Vec<Option<usize>>,
    /// 这个位置上的四个字节要填“到那个记号有多远”（从这四个字节的后面算起）。
    fixups: Vec<(usize, Label)>,
    /// 这个位置上的四个字节要填“到外面的第几个函数有多远”。外面的函数在哪里这里不知道：留着零，交给接这段机器码的一方去填。
    pub outside: Vec<(usize, usize)>,
}

impl Asm {
    pub fn new() -> Asm {
        Asm::default()
    }

    pub fn pos(&self) -> usize {
        self.code.len()
    }

    pub fn label(&mut self) -> Label {
        self.labels.push(None);
        Label(self.labels.len() as u32 - 1)
    }

    /// 记号定在这里。
    pub fn bind(&mut self, l: Label) {
        debug_assert!(self.labels[l.0 as usize].is_none(), "一个记号定了两次");
        self.labels[l.0 as usize] = Some(self.code.len());
    }

    pub fn here(&mut self) -> Label {
        let l = self.label();
        self.bind(l);
        l
    }

    /// 一个定在已经写好的第 `pos` 个字节上的记号。
    pub fn label_at(&mut self, pos: usize) -> Label {
        self.labels.push(Some(pos));
        Label(self.labels.len() as u32 - 1)
    }

    /// 原样放进去的字节：写在程序里的文字。
    pub fn bytes(&mut self, data: &[u8]) {
        self.code.extend_from_slice(data);
    }

    /// 把“有多远”都填上，交出机器码。
    pub fn finish(mut self) -> Result<Vec<u8>, String> {
        for (pos, l) in &self.fixups {
            let target = self.labels[l.0 as usize].ok_or("机器码里有一个记号没有定下位置")?;
            let far = i32::try_from(target as i64 - (*pos as i64 + 4)).map_err(|_| "机器码太长了：一次跳不过去")?;
            self.code[*pos..*pos + 4].copy_from_slice(&far.to_le_bytes());
        }
        Ok(self.code)
    }

    fn rel(&mut self, l: Label) {
        self.fixups.push((self.code.len(), l));
        self.code.extend_from_slice(&[0; 4]);
    }

    fn imm(&mut self, imm: i32) {
        self.code.extend_from_slice(&imm.to_le_bytes());
    }

    /// 操作码加上“寄存器，寄存器”。`reg` 也可以是操作码的一部分（`/3` 这种）。
    fn op_reg(&mut self, wide: bool, opcode: &[u8], reg: u8, rm: u8) {
        let rex = 0x40 | u8::from(wide) << 3 | (reg >> 3) << 2 | (rm >> 3);
        if rex != 0x40 {
            self.code.push(rex);
        }
        self.code.extend_from_slice(opcode);
        self.code.push(0xC0 | (reg & 7) << 3 | (rm & 7));
    }

    /// 操作码加上“寄存器，内存”。
    fn op_mem(&mut self, wide: bool, opcode: &[u8], reg: u8, m: Mem) {
        debug_assert!(m.index != Some(Reg::Rsp), "Rsp 不能当变址");
        let (base, index) = (m.base.n(), m.index.map_or(0, Reg::n));
        let rex = 0x40 | u8::from(wide) << 3 | (reg >> 3) << 2 | (index >> 3) << 1 | (base >> 3);
        if rex != 0x40 {
            self.code.push(rex);
        }
        self.code.extend_from_slice(opcode);
        if m.index.is_some() || base & 7 == 4 {
            // 带变址的，和基址是 Rsp 的，要多写一个字节说明。
            self.code.push(0x80 | (reg & 7) << 3 | 4);
            self.code.push(m.index.map_or(4, |i| i.n() & 7) << 3 | (base & 7));
        } else {
            self.code.push(0x80 | (reg & 7) << 3 | (base & 7));
        }
        self.imm(m.disp);
    }

    // ── 搬运 ──────────────────────────────────────────────

    pub fn mov(&mut self, dst: Reg, src: Reg) {
        self.op_reg(true, &[0x89], src.n(), dst.n());
    }

    pub fn movi(&mut self, dst: Reg, imm: i64) {
        match i32::try_from(imm) {
            Ok(small) => {
                self.op_reg(true, &[0xC7], 0, dst.n());
                self.imm(small);
            }
            Err(_) => {
                self.code.push(0x48 | dst.n() >> 3);
                self.code.push(0xB8 | (dst.n() & 7));
                self.code.extend_from_slice(&imm.to_le_bytes());
            }
        }
    }

    pub fn load(&mut self, dst: Reg, m: Mem) {
        self.op_mem(true, &[0x8B], dst.n(), m);
    }

    pub fn store(&mut self, m: Mem, src: Reg) {
        self.op_mem(true, &[0x89], src.n(), m);
    }

    pub fn storei(&mut self, m: Mem, imm: i32) {
        self.op_mem(true, &[0xC7], 0, m);
        self.imm(imm);
    }

    /// 读一个字节，高位补零。
    pub fn loadb(&mut self, dst: Reg, m: Mem) {
        self.op_mem(true, &[0x0F, 0xB6], dst.n(), m);
    }

    /// 写一个字节：`src` 的最低八位。只能是 Rax、Rcx、Rdx、Rbx。
    pub fn storeb(&mut self, m: Mem, src: Reg) {
        debug_assert!(src.n() < 4);
        self.op_mem(false, &[0x88], src.n(), m);
    }

    pub fn storebi(&mut self, m: Mem, imm: u8) {
        self.op_mem(false, &[0xC6], 0, m);
        self.code.push(imm);
    }

    /// 算出地址，不读。
    pub fn lea(&mut self, dst: Reg, m: Mem) {
        self.op_mem(true, &[0x8D], dst.n(), m);
    }

    /// 那个记号的地址（相对于现在这条指令算的，所以这段机器码放在哪里都能跑）。
    pub fn lea_label(&mut self, dst: Reg, l: Label) {
        self.code.push(0x48 | (dst.n() >> 3) << 2);
        self.code.push(0x8D);
        self.code.push((dst.n() & 7) << 3 | 5);
        self.rel(l);
    }

    /// 从 Rsi 指的地方往 Rdi 指的地方搬 Rcx 个 8 字节，从低到高。
    pub fn rep_movsq(&mut self) {
        self.code.extend_from_slice(&[0xF3, 0x48, 0xA5]);
    }

    /// 把 Rax 往 Rdi 指的地方写 Rcx 遍，每遍 8 字节，从低到高。
    pub fn rep_stosq(&mut self) {
        self.code.extend_from_slice(&[0xF3, 0x48, 0xAB]);
    }

    pub fn push(&mut self, r: Reg) {
        if r.n() >= 8 {
            self.code.push(0x41);
        }
        self.code.push(0x50 | (r.n() & 7));
    }

    pub fn pop(&mut self, r: Reg) {
        if r.n() >= 8 {
            self.code.push(0x41);
        }
        self.code.push(0x58 | (r.n() & 7));
    }

    /// 往栈上压 8 个字节的零。
    pub fn push_zero(&mut self) {
        self.code.extend_from_slice(&[0x6A, 0x00]);
    }

    // ── 算术 ──────────────────────────────────────────────

    pub fn alu(&mut self, op: Alu, dst: Reg, src: Reg) {
        self.op_reg(true, &[op as u8 | 1], src.n(), dst.n());
    }

    /// `dst = dst 运算 [m]`。
    pub fn alu_m(&mut self, op: Alu, dst: Reg, m: Mem) {
        self.op_mem(true, &[op as u8 | 3], dst.n(), m);
    }

    pub fn alui(&mut self, op: Alu, dst: Reg, imm: i32) {
        self.op_reg(true, &[0x81], op as u8 >> 3, dst.n());
        self.imm(imm);
    }

    /// `[m] = [m] 运算 imm`。
    pub fn alui_m(&mut self, op: Alu, m: Mem, imm: i32) {
        self.op_mem(true, &[0x81], op as u8 >> 3, m);
        self.imm(imm);
    }

    /// 比一个字节。
    pub fn cmpbi(&mut self, m: Mem, imm: u8) {
        self.op_mem(false, &[0x80], 7, m);
        self.code.push(imm);
    }

    /// 两个做“与”，只看结果是不是零、是不是负的。
    pub fn test(&mut self, a: Reg, b: Reg) {
        self.op_reg(true, &[0x85], b.n(), a.n());
    }

    /// 有符号的乘法；装不下的话溢出标志会立起来。
    pub fn imul(&mut self, dst: Reg, src: Reg) {
        self.op_reg(true, &[0x0F, 0xAF], dst.n(), src.n());
    }

    /// 有符号地把 Rax 乘上 `r`，结果两个字都留着：低的在 Rax，高的在 Rdx。装得下，不会溢出。
    pub fn imul_wide(&mut self, r: Reg) {
        self.op_reg(true, &[0xF7], 5, r.n());
    }

    pub fn imuli(&mut self, dst: Reg, src: Reg, imm: i32) {
        self.op_reg(true, &[0x69], dst.n(), src.n());
        self.imm(imm);
    }

    pub fn neg(&mut self, r: Reg) {
        self.op_reg(true, &[0xF7], 3, r.n());
    }

    /// Rax 的符号铺满 Rdx：有符号除法之前要做。
    pub fn cqo(&mut self) {
        self.code.extend_from_slice(&[0x48, 0x99]);
    }

    /// 有符号地用 Rdx:Rax 除以 `r`：商在 Rax，余数在 Rdx。向零取整，余数的符号跟着被除数。
    pub fn idiv(&mut self, r: Reg) {
        self.op_reg(true, &[0xF7], 7, r.n());
    }

    /// 同上，无符号的。
    pub fn div(&mut self, r: Reg) {
        self.op_reg(true, &[0xF7], 6, r.n());
    }

    /// 上一次比较的结果合这个条件，Rax 就是 1，不然是 0。
    pub fn set(&mut self, cc: Cc) {
        self.code.extend_from_slice(&[0x0F, 0x90 | cc as u8, 0xC0, 0x0F, 0xB6, 0xC0]);
    }

    // ── 跳转 ──────────────────────────────────────────────

    pub fn jmp(&mut self, l: Label) {
        self.code.push(0xE9);
        self.rel(l);
    }

    pub fn jcc(&mut self, cc: Cc, l: Label) {
        self.code.extend_from_slice(&[0x0F, 0x80 | cc as u8]);
        self.rel(l);
    }

    pub fn call(&mut self, l: Label) {
        self.code.push(0xE8);
        self.rel(l);
    }

    /// 调用外面的第 `k` 个函数。往哪里跳现在填不了，位置记在 [`Asm::outside`] 里。
    pub fn call_outside(&mut self, k: usize) {
        self.code.push(0xE8);
        self.outside.push((self.code.len(), k));
        self.code.extend_from_slice(&[0; 4]);
    }

    pub fn ret(&mut self) {
        self.code.push(0xC3);
    }

    pub fn syscall(&mut self) {
        self.code.extend_from_slice(&[0x0F, 0x05]);
    }
}

#[cfg(test)]
mod tests {
    use super::Reg::*;
    use super::*;

    fn one(write: impl FnOnce(&mut Asm)) -> Vec<u8> {
        let mut a = Asm::new();
        write(&mut a);
        a.finish().unwrap()
    }

    type Case = (Vec<u8>, &'static [u8], &'static str);

    /// 每种写法：我们写出来的字节，该是哪些字节，读回去该是哪条指令（GNU objdump 的写法，多个空格并成一个）。
    fn cases() -> Vec<Case> {
        fn c(write: impl FnOnce(&mut Asm), bytes: &'static [u8], text: &'static str) -> Case {
            (one(write), bytes, text)
        }
        vec![
            c(|a| a.mov(Rbp, Rsp), &[0x48, 0x89, 0xE5], "mov rbp,rsp"),
            c(|a| a.mov(R8, Rdx), &[0x49, 0x89, 0xD0], "mov r8,rdx"),
            c(|a| a.mov(Rcx, R11), &[0x4C, 0x89, 0xD9], "mov rcx,r11"),
            c(|a| a.movi(Rax, 1), &[0x48, 0xC7, 0xC0, 1, 0, 0, 0], "mov rax,0x1"),
            c(|a| a.movi(R9, -1), &[0x49, 0xC7, 0xC1, 0xFF, 0xFF, 0xFF, 0xFF], "mov r9,0xffffffffffffffff"),
            c(|a| a.movi(Rdx, i64::MIN), &[0x48, 0xBA, 0, 0, 0, 0, 0, 0, 0, 0x80], "movabs rdx,0x8000000000000000"),
            c(|a| a.movi(R10, 0x1_0000_0000), &[0x49, 0xBA, 0, 0, 0, 0, 1, 0, 0, 0], "movabs r10,0x100000000"),
            c(|a| a.load(Rax, at(Rbp, 16)), &[0x48, 0x8B, 0x85, 16, 0, 0, 0], "mov rax,QWORD PTR [rbp+0x10]"),
            c(|a| a.load(Rcx, at(Rsp, 8)), &[0x48, 0x8B, 0x8C, 0x24, 8, 0, 0, 0], "mov rcx,QWORD PTR [rsp+0x8]"),
            c(|a| a.store(at(Rdi, 48), Rsi), &[0x48, 0x89, 0xB7, 48, 0, 0, 0], "mov QWORD PTR [rdi+0x30],rsi"),
            c(|a| a.store(at(Rsp, 0), Rcx), &[0x48, 0x89, 0x8C, 0x24, 0, 0, 0, 0], "mov QWORD PTR [rsp+0x0],rcx"),
            c(|a| a.storei(at(Rbp, 8), 1), &[0x48, 0xC7, 0x85, 8, 0, 0, 0, 1, 0, 0, 0], "mov QWORD PTR [rbp+0x8],0x1"),
            c(|a| a.loadb(Rax, at(Rsi, 0)), &[0x48, 0x0F, 0xB6, 0x86, 0, 0, 0, 0], "movzx rax,BYTE PTR [rsi+0x0]"),
            c(|a| a.loadb(R10, at2(R10, R9, 0)), &[0x4F, 0x0F, 0xB6, 0x94, 0x0A, 0, 0, 0, 0], "movzx r10,BYTE PTR [r10+r9*1+0x0]"),
            c(|a| a.loadb(Rax, at2(Rsi, R8, -1)), &[0x4A, 0x0F, 0xB6, 0x84, 0x06, 0xFF, 0xFF, 0xFF, 0xFF], "movzx rax,BYTE PTR [rsi+r8*1-0x1]"),
            c(|a| a.storeb(at(Rsi, 0), Rdx), &[0x88, 0x96, 0, 0, 0, 0], "mov BYTE PTR [rsi+0x0],dl"),
            c(|a| a.storebi(at(Rsi, 0), b'-'), &[0xC6, 0x86, 0, 0, 0, 0, b'-'], "mov BYTE PTR [rsi+0x0],0x2d"),
            c(|a| a.lea(Rsi, at2(Rbp, Rax, 24)), &[0x48, 0x8D, 0xB4, 0x05, 24, 0, 0, 0], "lea rsi,[rbp+rax*1+0x18]"),
            c(|a| a.lea(R9, at(Rax, -65)), &[0x4C, 0x8D, 0x88, 0xBF, 0xFF, 0xFF, 0xFF], "lea r9,[rax-0x41]"),
            c(|a| a.lea(Rsp, at(Rbp, 64)), &[0x48, 0x8D, 0xA5, 64, 0, 0, 0], "lea rsp,[rbp+0x40]"),
            c(|a| a.alu(Alu::Add, Rax, Rcx), &[0x48, 0x01, 0xC8], "add rax,rcx"),
            c(|a| a.alu(Alu::Cmp, Rax, R8), &[0x4C, 0x39, 0xC0], "cmp rax,r8"),
            c(|a| a.alu(Alu::Sub, R8, Rcx), &[0x49, 0x29, 0xC8], "sub r8,rcx"),
            c(|a| a.alu_m(Alu::Cmp, Rax, at(Rbp, 8)), &[0x48, 0x3B, 0x85, 8, 0, 0, 0], "cmp rax,QWORD PTR [rbp+0x8]"),
            c(|a| a.alui(Alu::Xor, Rax, 1), &[0x48, 0x81, 0xF0, 1, 0, 0, 0], "xor rax,0x1"),
            c(|a| a.alui(Alu::Add, Rsp, 16), &[0x48, 0x81, 0xC4, 16, 0, 0, 0], "add rsp,0x10"),
            c(|a| a.alui(Alu::Cmp, R9, 25), &[0x49, 0x81, 0xF9, 25, 0, 0, 0], "cmp r9,0x19"),
            c(|a| a.alui_m(Alu::Cmp, at(Rdi, 40), 0), &[0x48, 0x81, 0xBF, 40, 0, 0, 0, 0, 0, 0, 0], "cmp QWORD PTR [rdi+0x28],0x0"),
            c(|a| a.cmpbi(at2(Rsi, Rdx, 0), 0), &[0x80, 0xBC, 0x16, 0, 0, 0, 0, 0], "cmp BYTE PTR [rsi+rdx*1+0x0],0x0"),
            c(|a| a.test(Rax, Rax), &[0x48, 0x85, 0xC0], "test rax,rax"),
            c(|a| a.imul(Rax, Rcx), &[0x48, 0x0F, 0xAF, 0xC1], "imul rax,rcx"),
            c(|a| a.imuli(Rcx, Rcx, 10), &[0x48, 0x69, 0xC9, 10, 0, 0, 0], "imul rcx,rcx,0xa"),
            c(|a| a.neg(Rax), &[0x48, 0xF7, 0xD8], "neg rax"),
            c(|a| a.cqo(), &[0x48, 0x99], "cqo"),
            c(|a| a.idiv(Rcx), &[0x48, 0xF7, 0xF9], "idiv rcx"),
            c(|a| a.div(Rcx), &[0x48, 0xF7, 0xF1], "div rcx"),
            c(|a| a.set(Cc::L), &[0x0F, 0x9C, 0xC0, 0x0F, 0xB6, 0xC0], "setl al; movzx eax,al"),
            c(|a| a.push(Rbp), &[0x55], "push rbp"),
            c(|a| a.pop(R9), &[0x41, 0x59], "pop r9"),
            c(|a| a.rep_movsq(), &[0xF3, 0x48, 0xA5], "rep movs QWORD PTR es:[rdi],QWORD PTR ds:[rsi]"),
            c(|a| a.alu(Alu::Or, Rax, Rcx), &[0x48, 0x09, 0xC8], "or rax,rcx"),
            c(|a| a.alu(Alu::And, Rax, Rcx), &[0x48, 0x21, 0xC8], "and rax,rcx"),
            c(|a| a.alu_m(Alu::Add, Rax, at(Rbp, 8)), &[0x48, 0x03, 0x85, 8, 0, 0, 0], "add rax,QWORD PTR [rbp+0x8]"),
            c(|a| a.alu_m(Alu::Sub, Rax, at(Rbp, 8)), &[0x48, 0x2B, 0x85, 8, 0, 0, 0], "sub rax,QWORD PTR [rbp+0x8]"),
            c(|a| a.alui_m(Alu::Add, at(Rbp, 8), 1), &[0x48, 0x81, 0x85, 8, 0, 0, 0, 1, 0, 0, 0], "add QWORD PTR [rbp+0x8],0x1"),
            c(|a| a.alui(Alu::Sub, Rcx, 1), &[0x48, 0x81, 0xE9, 1, 0, 0, 0], "sub rcx,0x1"),
            c(|a| a.alui(Alu::Or, R8, 0x20), &[0x49, 0x81, 0xC8, 0x20, 0, 0, 0], "or r8,0x20"),
            c(|a| a.imuli(Rax, Rax, 16), &[0x48, 0x69, 0xC0, 16, 0, 0, 0], "imul rax,rax,0x10"),
            c(|a| a.storeb(at(R8, 0), Rdx), &[0x41, 0x88, 0x90, 0, 0, 0, 0], "mov BYTE PTR [r8+0x0],dl"),
            c(|a| a.storebi(at(R8, 0), b'-'), &[0x41, 0xC6, 0x80, 0, 0, 0, 0, b'-'], "mov BYTE PTR [r8+0x0],0x2d"),
            c(|a| a.load(Rsi, at(Rbx, 24)), &[0x48, 0x8B, 0xB3, 24, 0, 0, 0], "mov rsi,QWORD PTR [rbx+0x18]"),
            c(|a| a.lea(Rdx, at(Rsp, 32)), &[0x48, 0x8D, 0x94, 0x24, 32, 0, 0, 0], "lea rdx,[rsp+0x20]"),
            c(|a| a.lea(R10, at2(Rsi, Rax, 0)), &[0x4C, 0x8D, 0x94, 0x06, 0, 0, 0, 0], "lea r10,[rsi+rax*1+0x0]"),
            c(|a| a.loadb(R11, at2(Rdi, R9, 0)), &[0x4E, 0x0F, 0xB6, 0x9C, 0x0F, 0, 0, 0, 0], "movzx r11,BYTE PTR [rdi+r9*1+0x0]"),
            c(|a| a.test(R9, R9), &[0x4D, 0x85, 0xC9], "test r9,r9"),
            c(|a| a.neg(Rcx), &[0x48, 0xF7, 0xD9], "neg rcx"),
            c(|a| a.set(Cc::Ge), &[0x0F, 0x9D, 0xC0, 0x0F, 0xB6, 0xC0], "setge al; movzx eax,al"),
            c(|a| a.set(Cc::E), &[0x0F, 0x94, 0xC0, 0x0F, 0xB6, 0xC0], "sete al; movzx eax,al"),
            c(|a| a.push(Rsi), &[0x56], "push rsi"),
            c(|a| a.pop(Rdx), &[0x5A], "pop rdx"),
            c(|a| a.push_zero(), &[0x6A, 0x00], "push 0x0"),
            c(|a| a.ret(), &[0xC3], "ret"),
            c(|a| a.syscall(), &[0x0F, 0x05], "syscall"),
            // 调用外面的函数用到的那几种。
            c(|a| a.store(at(Rbp, 8), Rsp), &[0x48, 0x89, 0xA5, 8, 0, 0, 0], "mov QWORD PTR [rbp+0x8],rsp"),
            c(|a| a.load(Rsp, at(Rbp, 8)), &[0x48, 0x8B, 0xA5, 8, 0, 0, 0], "mov rsp,QWORD PTR [rbp+0x8]"),
            c(|a| a.alui(Alu::And, Rsp, -16), &[0x48, 0x81, 0xE4, 0xF0, 0xFF, 0xFF, 0xFF], "and rsp,0xfffffffffffffff0"),
            c(|a| a.call_outside(0), &[0xE8, 0, 0, 0, 0], "call 0x5"),
            c(|a| a.rep_stosq(), &[0xF3, 0x48, 0xAB], "rep stos QWORD PTR es:[rdi],rax"),
            c(|a| a.imul_wide(Rcx), &[0x48, 0xF7, 0xE9], "imul rcx"),
            c(|a| a.alu(Alu::Add, R8, Rax), &[0x49, 0x01, 0xC0], "add r8,rax"),
            c(|a| a.alu(Alu::Adc, R9, Rdx), &[0x49, 0x11, 0xD1], "adc r9,rdx"),
            c(|a| a.alui(Alu::And, Rax, 0xC0), &[0x48, 0x81, 0xE0, 0xC0, 0, 0, 0], "and rax,0xc0"),
            c(|a| a.alu(Alu::Cmp, R9, Rcx), &[0x49, 0x39, 0xC9], "cmp r9,rcx"),
            c(|a| a.alu(Alu::Sub, Rcx, Rax), &[0x48, 0x29, 0xC1], "sub rcx,rax"),
            c(|a| a.mov(Rax, R8), &[0x4C, 0x89, 0xC0], "mov rax,r8"),
            c(|a| a.test(R8, R8), &[0x4D, 0x85, 0xC0], "test r8,r8"),
            c(|a| a.loadb(Rax, at(R8, 0)), &[0x49, 0x0F, 0xB6, 0x80, 0, 0, 0, 0], "movzx rax,BYTE PTR [r8+0x0]"),
            c(|a| a.loadb(Rax, at2(R8, R9, 0)), &[0x4B, 0x0F, 0xB6, 0x84, 0x08, 0, 0, 0, 0], "movzx rax,BYTE PTR [r8+r9*1+0x0]"),
            c(|a| a.load(R9, at(Rbp, 16)), &[0x4C, 0x8B, 0x8D, 16, 0, 0, 0], "mov r9,QWORD PTR [rbp+0x10]"),
            // 按字节看文字用到的那几种。
            c(|a| a.loadb(Rax, at2(Rcx, Rax, 0)), &[0x48, 0x0F, 0xB6, 0x84, 0x01, 0, 0, 0, 0], "movzx rax,BYTE PTR [rcx+rax*1+0x0]"),
            c(|a| a.alu_m(Alu::Cmp, Rcx, at(Rbp, 8)), &[0x48, 0x3B, 0x8D, 8, 0, 0, 0], "cmp rcx,QWORD PTR [rbp+0x8]"),
            c(|a| a.store(at(Rbp, 8), R8), &[0x4C, 0x89, 0x85, 8, 0, 0, 0], "mov QWORD PTR [rbp+0x8],r8"),
            c(|a| a.mov(R9, Rax), &[0x49, 0x89, 0xC1], "mov r9,rax"),
            c(|a| a.alu(Alu::Add, R8, Rcx), &[0x49, 0x01, 0xC8], "add r8,rcx"),
            c(|a| a.load(R8, at(Rbp, 16)), &[0x4C, 0x8B, 0x85, 16, 0, 0, 0], "mov r8,QWORD PTR [rbp+0x10]"),
            // 往缓冲区里写一个成员用到的那几种。
            c(|a| a.lea(Rdi, at2(Rbp, Rax, 24)), &[0x48, 0x8D, 0xBC, 0x05, 24, 0, 0, 0], "lea rdi,[rbp+rax*1+0x18]"),
            c(|a| a.load(Rcx, at(Rbp, 16)), &[0x48, 0x8B, 0x8D, 16, 0, 0, 0], "mov rcx,QWORD PTR [rbp+0x10]"),
            c(|a| a.store(at(Rdi, 8), Rcx), &[0x48, 0x89, 0x8F, 8, 0, 0, 0], "mov QWORD PTR [rdi+0x8],rcx"),
            // 函数调用自己用到的那几种。
            c(|a| a.alui_m(Alu::Cmp, at(Rbp, 8), 0), &[0x48, 0x81, 0xBD, 8, 0, 0, 0, 0, 0, 0, 0], "cmp QWORD PTR [rbp+0x8],0x0"),
            c(|a| a.alui_m(Alu::Sub, at(Rbp, 8), 1), &[0x48, 0x81, 0xAD, 8, 0, 0, 0, 1, 0, 0, 0], "sub QWORD PTR [rbp+0x8],0x1"),
            c(|a| a.alui(Alu::Cmp, Rax, 64), &[0x48, 0x81, 0xF8, 64, 0, 0, 0], "cmp rax,0x40"),
            c(|a| a.push(Rax), &[0x50], "push rax"),
            c(|a| a.pop(Rax), &[0x58], "pop rax"),
            c(|a| a.lea(Rsi, at(Rbp, 64)), &[0x48, 0x8D, 0xB5, 64, 0, 0, 0], "lea rsi,[rbp+0x40]"),
            c(|a| a.lea(Rdi, at(Rbp, 64)), &[0x48, 0x8D, 0xBD, 64, 0, 0, 0], "lea rdi,[rbp+0x40]"),
            c(|a| a.alui(Alu::Sub, Rsi, 8), &[0x48, 0x81, 0xEE, 8, 0, 0, 0], "sub rsi,0x8"),
            c(|a| a.load(Rax, at(Rsi, 0)), &[0x48, 0x8B, 0x86, 0, 0, 0, 0], "mov rax,QWORD PTR [rsi+0x0]"),
            c(|a| a.mov(Rsi, Rsp), &[0x48, 0x89, 0xE6], "mov rsi,rsp"),
            c(|a| a.mov(Rsp, Rsi), &[0x48, 0x89, 0xF4], "mov rsp,rsi"),
            // 从标准输入读、看是不是 UTF-8 用到的那几种。
            c(|a| a.movi(R10, 0xA0), &[0x49, 0xC7, 0xC2, 0xA0, 0, 0, 0], "mov r10,0xa0"),
            c(|a| a.movi(R11, 0xBF), &[0x49, 0xC7, 0xC3, 0xBF, 0, 0, 0], "mov r11,0xbf"),
            c(|a| a.movi(R8, 0x1000_0000), &[0x49, 0xC7, 0xC0, 0, 0, 0, 0x10], "mov r8,0x10000000"),
            c(|a| a.alu(Alu::Cmp, R8, R9), &[0x4D, 0x39, 0xC8], "cmp r8,r9"),
            c(|a| a.alu(Alu::Cmp, Rax, R10), &[0x4C, 0x39, 0xD0], "cmp rax,r10"),
            c(|a| a.alu(Alu::Cmp, Rax, R11), &[0x4C, 0x39, 0xD8], "cmp rax,r11"),
            c(|a| a.alu(Alu::Add, R9, Rbx), &[0x49, 0x01, 0xD9], "add r9,rbx"),
            c(|a| a.mov(R9, R8), &[0x4D, 0x89, 0xC1], "mov r9,r8"),
            c(|a| a.alui_m(Alu::Cmp, at(Rsp, 0), 1), &[0x48, 0x81, 0xBC, 0x24, 0, 0, 0, 0, 1, 0, 0, 0], "cmp QWORD PTR [rsp+0x0],0x1"),
            c(|a| a.lea(Rdx, at(Rdi, 16)), &[0x48, 0x8D, 0x97, 16, 0, 0, 0], "lea rdx,[rdi+0x10]"),
            // 自己带栈的程序换栈、把缓冲区一个成员一个成员印出来用到的那几种。
            c(|a| a.movi(Rsp, 0x4800_0000), &[0x48, 0xC7, 0xC4, 0, 0, 0, 0x48], "mov rsp,0x48000000"),
            c(|a| a.store(at(Rdx, 8), Rax), &[0x48, 0x89, 0x82, 8, 0, 0, 0], "mov QWORD PTR [rdx+0x8],rax"),
            c(|a| a.alu_m(Alu::Cmp, Rax, at(Rcx, 0)), &[0x48, 0x3B, 0x81, 0, 0, 0, 0], "cmp rax,QWORD PTR [rcx+0x0]"),
            c(|a| a.loadb(Rax, at2(Rcx, Rax, 8)), &[0x48, 0x0F, 0xB6, 0x84, 0x01, 8, 0, 0, 0], "movzx rax,BYTE PTR [rcx+rax*1+0x8]"),
            c(|a| a.lea(Rsi, at2(Rcx, Rax, 8)), &[0x48, 0x8D, 0xB4, 0x01, 8, 0, 0, 0], "lea rsi,[rcx+rax*1+0x8]"),
            c(|a| a.storei(at(Rsp, 16), 0), &[0x48, 0xC7, 0x84, 0x24, 16, 0, 0, 0, 0, 0, 0, 0], "mov QWORD PTR [rsp+0x10],0x0"),
            c(|a| a.alui_m(Alu::Add, at(Rsp, 16), 1), &[0x48, 0x81, 0x84, 0x24, 16, 0, 0, 0, 1, 0, 0, 0], "add QWORD PTR [rsp+0x10],0x1"),
        ]
    }

    #[test]
    fn the_bytes_are_the_ones_we_mean() {
        for (got, want, text) in cases() {
            assert_eq!(got, want, "{text}");
        }
    }

    /// 让别人的工具把这些字节读回去，看是不是我们想写的那条指令。要有 GNU objdump（Linux 上跑）：
    /// `cargo test -p wye-native --lib objdump -- --ignored`。
    #[test]
    #[ignore]
    fn objdump_reads_them_back() {
        let file = std::env::temp_dir().join(format!("wye-native-asm-{}.bin", std::process::id()));
        for (bytes, _, want) in cases() {
            std::fs::write(&file, &bytes).unwrap();
            let out = std::process::Command::new("objdump").args(["-D", "-b", "binary", "-mi386:x86-64", "-M", "intel"]).arg(&file).output().expect("要有 objdump");
            assert!(out.status.success());
            // 每行是“位置:<制表符>字节<制表符>指令”；字节太多时会另起一行，那一行没有指令。
            let read: Vec<String> = String::from_utf8(out.stdout).unwrap().lines().filter_map(|l| l.split('\t').nth(2)).map(|l| l.split_whitespace().collect::<Vec<_>>().join(" ")).filter(|l| !l.is_empty()).collect();
            assert_eq!(read.join("; "), want, "{bytes:02x?}");
        }
        std::fs::remove_file(file).unwrap();
    }

    #[test]
    fn jumps_are_measured_from_the_end_of_the_instruction() {
        // 往回跳到自己：E9 后面是 -5。
        assert_eq!(
            one(|a| {
                let l = a.here();
                a.jmp(l);
            }),
            [0xE9, 0xFB, 0xFF, 0xFF, 0xFF]
        );
        // 往前跳过一条 ret。
        assert_eq!(
            one(|a| {
                let l = a.label();
                a.jcc(Cc::Ne, l);
                a.ret();
                a.bind(l);
            }),
            [0x0F, 0x85, 1, 0, 0, 0, 0xC3]
        );
        // 取后面那段文字的地址：从这条指令的末尾数起，隔着一条 ret。
        assert_eq!(
            one(|a| {
                let l = a.label();
                a.lea_label(Rdi, l);
                a.ret();
                a.bind(l);
                a.bytes(b"x");
            }),
            [0x48, 0x8D, 0x3D, 1, 0, 0, 0, 0xC3, b'x']
        );
        let mut a = Asm::new();
        let nowhere = a.label();
        a.call(nowhere);
        assert!(a.finish().is_err());
    }
}
