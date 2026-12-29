//! 把机器码装进 Linux 认的文件里（ELF）：一种是给链接器的（`.o`），一种是自己就能跑的。
//!
//! 两种都是这里一个字节一个字节写出来的，不经过汇编器和链接器。

use crate::lower::R;
use crate::{show, Native};

/// 自己就能跑的那一种，装进内存以后从这个地址开始。
const BASE: u64 = 0x40_0000;
const HEADER: usize = 64;
const SEGMENT: usize = 56;
const SECTION: usize = 64;
const SYMBOL: usize = 24;

#[derive(Default)]
struct Bytes(Vec<u8>);

impl Bytes {
    fn u8(&mut self, n: u8) {
        self.0.push(n);
    }

    fn u16(&mut self, n: u16) {
        self.0.extend_from_slice(&n.to_le_bytes());
    }

    fn u32(&mut self, n: u32) {
        self.0.extend_from_slice(&n.to_le_bytes());
    }

    fn u64(&mut self, n: u64) {
        self.0.extend_from_slice(&n.to_le_bytes());
    }

    fn pad(&mut self, align: usize, with: u8) {
        while self.0.len() % align != 0 {
            self.0.push(with);
        }
    }

    /// 文件最前面的 64 个字节。
    fn header(&mut self, kind: u16, entry: u64, segments: (u64, u16), sections: (u64, u16, u16)) {
        // 64 位、低位在前、版本 1、System V。
        self.0.extend_from_slice(&[0x7F, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
        self.u16(kind);
        // x86-64。
        self.u16(62);
        self.u32(1);
        self.u64(entry);
        self.u64(segments.0);
        self.u64(sections.0);
        self.u32(0);
        self.u16(HEADER as u16);
        self.u16(if segments.1 > 0 { SEGMENT as u16 } else { 0 });
        self.u16(segments.1);
        self.u16(if sections.1 > 0 { SECTION as u16 } else { 0 });
        self.u16(sections.1);
        self.u16(sections.2);
    }
}

/// 自己就能跑的程序，探针用的栈不超过这么多（4 MB）就用系统给主线程的那一块：通常是 8 MB，留一半。
/// 超过的，程序自己带一块（见 [`STACK_TOP`]）。
pub const MAX_OWN_STACK: u64 = 4 << 20;

/// 外面给的缓冲区（和从标准输入读进来的文字）放在这里：离机器码远远的一块，能读能写、不能执行。
const ROOM: u64 = 0x1000_0000;
/// 那一块最多到这里：512 MB。
const ROOM_END: u64 = 0x3000_0000;
/// 程序自己带的栈，顶在这里，往下要多少开多少（探针要的，加上入口那一段自己用的，再多留一页）。
/// 它下面紧挨着的地方什么都没有：真用超了是当场出错，不是写坏别的东西。
const STACK_TOP: u64 = 0x4800_0000;

/// 这个探针出成自己就能跑的程序，是不是从标准输入读、往标准输出写的那一种：正好收一段文字、往一个字节的缓冲区里写。
pub fn reads_input(native: &Native) -> bool {
    native.params.len() == 1 && native.outs.len() == 1 && native.outs[0].item == wye_core::ty::Ty::Byte
}

/// 一个自己就能跑的 Linux 程序（x86-64，静态的，不依赖任何库）：
/// 命令行上给它探针的各段文字，它把结果印出来。
///
/// 结束时的状态：0 是有结果；1 是有一段文字太长（印 `TooLong`）；2 是没有结果（印 `Broken`）；
/// 64 是参数的个数不对；74 是印不出去。
///
/// 探针收一段文字、往一个字节的缓冲区里写的话（[`reads_input`]），出来的是另一种：从标准输入读，把缓冲区里的字节写到标准输出，
/// 结果印到标准错误输出。状态多两个：3 是探针给出了 `Err`（标准输出上什么也没有）；65 是读进来的不是 UTF-8（印 `NotUtf8`）。
///
/// 往外写的探针别的样子：照旧从命令行收文字、印出结果，后面接着一行一个印出各个缓冲区里写了什么（`名字 = [成员, …]`）。
///
/// 探针要的栈超过 [`MAX_OWN_STACK`] 的，程序自己带一块那么大的栈，一进来就换过去；不超过的，出来的文件和以前一个字节不差。
pub fn executable(native: &Native) -> R<Vec<u8>> {
    if let Some(called) = native.outside.first() {
        return Err(format!(
            "{} 用了公理 `{}`：函数体在程序外面，自己就能跑的程序里没有地方放它。出给链接器的文件（不带 --exe），和给出 wye_axiom_{} 的代码接在一起",
            native.name, called.name, called.name
        ));
    }
    // 系统给主线程的那一块栈通常是 8 MB：探针要的比它的一半还多，就换到自己带的一块上去跑。
    let own = (native.stack > MAX_OWN_STACK).then_some(STACK_TOP);
    let (code, start, room, held) = if reads_input(native) { show::filter(native, ROOM, own)? } else { show::program(native, ROOM, own)? };
    if room > ROOM_END - ROOM {
        return Err(format!(
            "{} 要外面给的缓冲区一共 {} 字节：自己就能跑的程序里最多放 512 MB。出给链接器的文件（不带 --exe），或者把缓冲区的 max 写小一些",
            native.name, room
        ));
    }
    // 自己带的栈有多大：探针最多用的、调用它时压的返回地址、入口那一段自己留的和印东西时用的，再多留一页，凑成整页。
    let stack = (native.stack + 8 + held + 256 + 0x1000).next_multiple_of(0x1000);
    let segments = 2 + usize::from(room > 0) + usize::from(own.is_some());
    let at = HEADER + segments * SEGMENT;
    let total = (at + code.len()) as u64;
    let mut f = Bytes::default();
    // 2：能跑的程序。
    f.header(2, BASE + (at + start) as u64, (HEADER as u64, segments as u16), (0, 0, 0));
    // 一整段装进内存：能读、能执行，不能写。文件头也在里面，省得另外对齐。
    f.u32(1);
    f.u32(5);
    f.u64(0);
    f.u64(BASE);
    f.u64(BASE);
    f.u64(total);
    f.u64(total);
    f.u64(0x1000);
    if BASE + total > ROOM {
        return Err(format!("{} 的机器码太长了", native.name));
    }
    // 读写用的那一块、自己带的栈：文件里一个字节也不占，系统给的时候全是零。能读、能写，不能执行。
    for (at, size) in [(ROOM, room), (STACK_TOP - stack, if own.is_some() { stack } else { 0 })] {
        if size == 0 {
            continue;
        }
        f.u32(1);
        f.u32(6);
        f.u64(0);
        f.u64(at);
        f.u64(at);
        f.u64(0);
        f.u64(size);
        f.u64(0x1000);
    }
    // 栈不能执行。
    f.u32(0x6474_E551);
    f.u32(6);
    (0..5).for_each(|_| f.u64(0));
    f.u64(16);
    debug_assert_eq!(f.0.len(), at);
    f.0.extend_from_slice(&code);
    Ok(f.0)
}

/// 给链接器的文件：每个探针一个函数，名字是 `wye_` 加探针的名字，怎么调用见 [`Native`]。
///
/// 探针用了公理的话，文件里另有几个“要别人给”的符号，名字是 `wye_axiom_` 加公理的名字（见 [`crate::Called`]），
/// 和一张表，写着机器码的哪几处要填上它们的地址——链接器照着填。没有用公理的，文件里没有这两样。
pub fn object(probes: &[Native]) -> R<Vec<u8>> {
    // 外面的函数：几个探针用了同一个名字，找的就是同一个函数，写的得一样。
    let mut wanted: Vec<&crate::Called> = Vec::new();
    for called in probes.iter().flat_map(|p| &p.outside) {
        match wanted.iter().find(|w| w.name == called.name) {
            Some(w) if w.params != called.params || w.ret != called.ret => {
                return Err(format!("有两个探针都用了公理 `{}`，写的却不一样：接在一起以后它们找的是同一个函数 wye_axiom_{}", called.name, called.name));
            }
            Some(_) => {}
            None => wanted.push(called),
        }
        if probes.iter().any(|p| p.name == format!("axiom_{}", called.name)) {
            return Err(format!("探针 axiom_{} 和公理 `{}` 在文件里是同一个名字 wye_axiom_{}：给探针换一个名字", called.name, called.name, called.name));
        }
    }
    // 机器码一个接一个，各自从 16 的倍数开始；空出来的地方填上“停下”。
    let mut text = Bytes::default();
    let mut names = Bytes::default();
    let mut symbols = Bytes::default();
    let mut fills = Bytes::default();
    names.u8(0);
    (0..SYMBOL).for_each(|_| symbols.u8(0));
    for (i, p) in probes.iter().enumerate() {
        if probes[..i].iter().any(|q| q.name == p.name) {
            return Err(format!("有两个探针都叫 {}", p.name));
        }
        text.pad(16, 0xCC);
        for called in &p.outside {
            // 符号表里：空的一个，各个探针，然后是外面的函数。
            let symbol = 1 + probes.len() + wanted.iter().position(|w| w.name == called.name).ok_or("外面的函数没有登记上")?;
            for site in &called.sites {
                if site + 4 > p.code.len() {
                    return Err("调用外面的函数的地方不在机器码里面".into());
                }
                // 这四个字节里填：那个函数的地址，减去这四个字节后面的地址（所以是 -4）。
                // 种类 4 是“调用一个函数”，链接器可以直接接过去，也可以经过它自己的跳板。
                fills.u64((text.0.len() + site) as u64);
                fills.u64((symbol as u64) << 32 | 4);
                fills.u64(-4i64 as u64);
            }
        }
        symbols.u32(names.0.len() as u32);
        // 别的文件看得见的函数。
        symbols.u8(0x12);
        symbols.u8(0);
        symbols.u16(1);
        symbols.u64(text.0.len() as u64);
        symbols.u64(p.code.len() as u64);
        names.0.extend_from_slice(format!("wye_{}\0", p.name).as_bytes());
        text.0.extend_from_slice(&p.code);
    }
    for called in &wanted {
        symbols.u32(names.0.len() as u32);
        // 别的文件看得见、这里没有的：在哪一节、多长都是零。
        symbols.u8(0x10);
        symbols.u8(0);
        symbols.u16(0);
        symbols.u64(0);
        symbols.u64(0);
        names.0.extend_from_slice(format!("wye_axiom_{}\0", called.name).as_bytes());
    }
    // 要填的那张表只在用得到的时候才有：没有用公理的探针，出来的文件和以前一个字节不差。
    let sections: &[&str] = if fills.0.is_empty() { &["", ".text", ".symtab", ".strtab", ".shstrtab", ".note.GNU-stack"] } else { &["", ".text", ".symtab", ".strtab", ".shstrtab", ".note.GNU-stack", ".rela.text"] };
    let mut titles = Bytes::default();
    let mut title_at = Vec::new();
    for name in sections {
        title_at.push(titles.0.len() as u32);
        titles.0.extend_from_slice(name.as_bytes());
        titles.u8(0);
    }

    let mut f = Bytes::default();
    f.0.resize(HEADER, 0);
    let place = |f: &mut Bytes, align: usize, data: &[u8]| {
        f.pad(align, 0);
        let at = f.0.len() as u64;
        f.0.extend_from_slice(data);
        (at, data.len() as u64)
    };
    let text = place(&mut f, 16, &text.0);
    let symbols = place(&mut f, 8, &symbols.0);
    let names = place(&mut f, 1, &names.0);
    let titles = place(&mut f, 1, &titles.0);
    let fills = place(&mut f, 8, &fills.0);
    f.pad(8, 0);
    let table = f.0.len() as u64;
    // 每一节：名字、种类、标志、在文件的哪里、多长、和哪一节有关、附带的数、对齐、每项多长。
    type Row = (u32, u64, (u64, u64), u32, u32, u64, u64);
    let rows: [Row; 7] = [
        (0, 0, (0, 0), 0, 0, 0, 0),
        // 机器码：要装进内存、能执行。
        (1, 2 | 4, text, 0, 0, 16, 0),
        // 符号表：名字在第 3 节；第 1 个起是别的文件看得见的。
        (2, 0, symbols, 3, 1, 8, SYMBOL as u64),
        (3, 0, names, 0, 0, 1, 0),
        (3, 0, titles, 0, 0, 1, 0),
        // 空的一节，只是个记号：这段代码不需要能执行的栈。
        (1, 0, (table, 0), 0, 0, 1, 0),
        // 要填的地方：带着加数的那一种；符号在第 2 节，填的是第 1 节（标志 0x40 说的就是“附带的数是一节的编号”）。
        (4, 0x40, fills, 2, 1, 8, 24),
    ];
    for (i, (kind, flags, (at, len), link, info, align, each)) in rows.into_iter().enumerate().take(sections.len()) {
        f.u32(title_at[i]);
        f.u32(kind);
        f.u64(flags);
        f.u64(0);
        f.u64(at);
        f.u64(len);
        f.u32(link);
        f.u32(info);
        f.u64(align);
        f.u64(each);
    }
    // 1：给链接器的文件。节的名字在第 4 节。
    let mut head = Bytes::default();
    head.header(1, 0, (0, 0), (table, sections.len() as u16, 4));
    f.0[..HEADER].copy_from_slice(&head.0);
    Ok(f.0)
}
