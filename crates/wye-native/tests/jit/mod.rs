//! 把机器码装进一块能执行的内存里，真的调用它，再把结果读成解释器给的那种数据。
//!
//! `unsafe` 只在这里：装载别人写的机器码本来就没法是安全的。后端自己（`src/`）一处也没有。

#![allow(unsafe_code, dead_code)]

use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Mutex;

use chitin_run::{Datum, Filled, Made};
use wye_core::ty::Ty;
use wye_native::{words, Called, Native};

#[cfg(windows)]
mod os {
    use std::ffi::c_void;

    #[link(name = "kernel32")]
    extern "system" {
        fn VirtualAlloc(at: *mut c_void, size: usize, kind: u32, protect: u32) -> *mut c_void;
        fn VirtualProtect(at: *mut c_void, size: usize, protect: u32, old: *mut u32) -> i32;
        fn VirtualFree(at: *mut c_void, size: usize, kind: u32) -> i32;
    }

    /// 要一块内存，把机器码抄进去，再改成“能读、能执行、不能写”。
    pub unsafe fn load(code: &[u8]) -> *mut u8 {
        // 0x3000：预留并提交；4：能读写；0x20：能读、能执行。
        let at = VirtualAlloc(std::ptr::null_mut(), code.len().max(1), 0x3000, 4).cast::<u8>();
        assert!(!at.is_null(), "要不到内存");
        std::ptr::copy_nonoverlapping(code.as_ptr(), at, code.len());
        let mut old = 0;
        assert!(VirtualProtect(at.cast(), code.len().max(1), 0x20, &mut old) != 0, "改不了内存的权限");
        at
    }

    pub unsafe fn free(at: *mut u8, _size: usize) {
        // 0x8000：整块还回去。
        VirtualFree(at.cast(), 0, 0x8000);
    }

    /// 要一块能读写的内存。
    pub unsafe fn room(size: usize) -> *mut u8 {
        let at = VirtualAlloc(std::ptr::null_mut(), size, 0x3000, 4).cast::<u8>();
        assert!(!at.is_null(), "要不到内存");
        at
    }

    /// 整块改成只能读，头尾各 `edge` 个字节改成碰不得。
    pub unsafe fn fence(at: *mut u8, size: usize, edge: usize) {
        let mut old = 0;
        // 2：只能读；1：碰不得。
        let done = VirtualProtect(at.cast(), size, 2, &mut old) != 0 && VirtualProtect(at.cast(), edge, 1, &mut old) != 0 && VirtualProtect(at.add(size - edge).cast(), edge, 1, &mut old) != 0;
        assert!(done, "改不了内存的权限");
    }
}

#[cfg(target_os = "linux")]
mod os {
    use std::ffi::c_void;

    extern "C" {
        fn mmap(at: *mut c_void, size: usize, protect: i32, flags: i32, file: i32, offset: i64) -> *mut c_void;
        fn mprotect(at: *mut c_void, size: usize, protect: i32) -> i32;
        fn munmap(at: *mut c_void, size: usize) -> i32;
    }

    pub unsafe fn load(code: &[u8]) -> *mut u8 {
        // 3：能读写；0x22：不对应文件、自己用；5：能读、能执行。
        let at = mmap(std::ptr::null_mut(), code.len().max(1), 3, 0x22, -1, 0);
        assert!(at as isize != -1, "要不到内存");
        std::ptr::copy_nonoverlapping(code.as_ptr(), at.cast::<u8>(), code.len());
        assert!(mprotect(at, code.len().max(1), 5) == 0, "改不了内存的权限");
        at.cast()
    }

    pub unsafe fn free(at: *mut u8, size: usize) {
        munmap(at.cast(), size.max(1));
    }

    /// 要一块能读写的内存。
    pub unsafe fn room(size: usize) -> *mut u8 {
        let at = mmap(std::ptr::null_mut(), size, 3, 0x22, -1, 0);
        assert!(at as isize != -1, "要不到内存");
        at.cast()
    }

    /// 整块改成只能读，头尾各 `edge` 个字节改成碰不得。
    pub unsafe fn fence(at: *mut u8, size: usize, edge: usize) {
        // 1：只能读；0：碰不得。
        let done = mprotect(at.cast(), size, 1) == 0 && mprotect(at.cast(), edge, 0) == 0 && mprotect(at.add(size - edge).cast(), edge, 0) == 0;
        assert!(done, "改不了内存的权限");
    }
}

/// 调用探针之前先换一块栈，出来再换回去。照 System V 的约定收五个参数：
/// 各段文字、放结果的地方、往里写的缓冲区（前三个原样留给探针）、新栈的顶、探针的入口。
///
/// ```text
/// push rbx; mov rbx, rsp; mov rsp, rcx; call r8; mov rsp, rbx; pop rbx; ret
/// ```
const HOP: [u8; 15] = [0x53, 0x48, 0x89, 0xE3, 0x48, 0x89, 0xCC, 0x41, 0xFF, 0xD0, 0x48, 0x89, 0xDC, 0x5B, 0xC3];
/// 探针调用外面的函数，先到这里：换回原来的那块栈（上面那一小段把它留在 Rbx 里，探针的机器码不碰 Rbx），
/// 再去调用测试里的 [`bridge`]；回来把栈换回探针的那一块。这样量出来的栈深只有探针自己的，外面的函数用多少不算在里面。
/// 多带两样给 [`bridge`]：这是哪一个函数（`INFO`），和探针调用的那一刻栈指针在哪里。
///
/// ```text
/// mov rax, rsp; mov rsp, rbx; and rsp, -16; push rax; push rax; mov rcx, rax
/// mov rdx, INFO; mov rax, BRIDGE; call rax; mov rsp, [rsp]; ret
/// ```
fn thunk(info: u64, bridge: u64) -> Vec<u8> {
    let mut code = vec![0x48, 0x89, 0xE0, 0x48, 0x89, 0xDC, 0x48, 0x83, 0xE4, 0xF0, 0x50, 0x50, 0x48, 0x89, 0xC1, 0x48, 0xBA];
    code.extend_from_slice(&info.to_le_bytes());
    code.extend_from_slice(&[0x48, 0xB8]);
    code.extend_from_slice(&bridge.to_le_bytes());
    code.extend_from_slice(&[0xFF, 0xD0, 0x48, 0x8B, 0x24, 0x24, 0xC3]);
    code
}

/// 外面的函数，测试里的两种给法。
#[derive(Clone, Copy)]
pub enum Outsider {
    /// 和解释器用的是同一个：收数据、交数据。交出来的文字在给它的文字里找到是哪一截，把那一截的地址交回去。
    Data(fn(&str, &[Datum]) -> Option<Datum>),
    /// 真的照机器码那一层的约定写的：自己读 `args`、自己写 `out`。用来交出解释器那一层写不出来的东西——乱指的地址、不是 0 也不是 1 的标记。
    Raw(extern "sysv64" fn(*const u64, *mut u64)),
}

struct Info {
    called: Called,
    how: Outsider,
    calls: AtomicU64,
    /// 调用当中看到的不对的事。那时候是在探针的机器码底下，不能当场报错，记下来出去再说。
    faults: Mutex<Vec<String>>,
}

/// 探针调用外面的函数时真正到的地方。
extern "sysv64" fn bridge(args: *const u64, out: *mut u64, info: *const Info, rsp: u64) {
    let info = unsafe { &*info };
    let fault = |why: String| info.faults.lock().unwrap().push(format!("{}：{why}", info.called.name));
    info.calls.fetch_add(1, Ordering::Relaxed);
    // 约定：调用的那一刻栈指针是 16 的倍数，所以压了返回地址以后差 8。
    if rsp % 16 != 8 {
        fault(format!("调用的那一刻栈没有对齐：{rsp:#x}"));
    }
    let given = unsafe { std::slice::from_raw_parts(args, info.called.arg_words as usize) };
    // 给外面的只能是探针自己算出来的：它进来之前栈上有什么（测试里是记号），不该到外面的函数手里。
    if given.contains(&UNTOUCHED) {
        fault("给它的参数里有探针进来之前栈上的东西".into());
    }
    let room = unsafe { std::slice::from_raw_parts_mut(out, info.called.out_words as usize) };
    if room.iter().any(|w| *w != 0) {
        fault("放结果的地方进来的时候不是零".into());
    }
    let f = match info.how {
        Outsider::Raw(f) => return f(args, out),
        Outsider::Data(f) => f,
    };
    let (mut at, mut texts, mut data) = (0, Vec::new(), Vec::new());
    for ty in &info.called.params {
        let width = words(ty).unwrap() as usize;
        match read(ty, &given[at..at + width], &mut texts) {
            Some(d) => data.push(d),
            None => return fault("给它的参数读不成数据".into()),
        }
        at += width;
    }
    match f(&info.called.name, &data) {
        Some(d) => {
            if !write(&info.called.ret, &d, room, &texts) {
                fault(format!("它交出来的 {d:?} 摆不进 {}", info.called.ret));
            }
        }
        None => fault("没有这个函数".into()),
    }
}

/// 照类型把几个字读成数据。文字记下它在哪里。
fn read(ty: &Ty, w: &[u64], texts: &mut Vec<(usize, usize)>) -> Option<Datum> {
    Some(match ty {
        Ty::Int => Datum::Int(w[0] as i64),
        Ty::Bool if w[0] <= 1 => Datum::Bool(w[0] == 1),
        Ty::Str => {
            let (at, len) = (w[0] as usize, w[1] as usize);
            texts.push((at, len));
            Datum::Str(String::from_utf8(unsafe { std::slice::from_raw_parts(at as *const u8, len) }.to_vec()).ok()?)
        }
        Ty::Option(inner) => match w[0] {
            0 => Datum::None,
            1 => Datum::Some(Box::new(read(inner, &w[1..], texts)?)),
            _ => return None,
        },
        Ty::Result(ok, err) => match w[0] {
            0 => Datum::Ok(Box::new(read(ok, &w[1..], texts)?)),
            1 => Datum::Err(Box::new(read(err, &w[1..], texts)?)),
            _ => return None,
        },
        Ty::Tuple(items) => {
            let mut at = 0;
            let mut out = Vec::new();
            for item in items {
                let from = at;
                at += words(item).unwrap() as usize;
                out.push(read(item, &w[from..at], texts)?);
            }
            Datum::Tuple(out)
        }
        _ => return None,
    })
}

/// 照类型把数据摆进几个字里。文字得是给它的某一段文字里的一截：找到是哪里，交那个地址；空的文字交一个零地址。
fn write(ty: &Ty, d: &Datum, w: &mut [u64], texts: &[(usize, usize)]) -> bool {
    match (ty, d) {
        (Ty::Int, Datum::Int(n)) => w[0] = *n as u64,
        (Ty::Bool, Datum::Bool(b)) => w[0] = u64::from(*b),
        (Ty::Str, Datum::Str(s)) if s.is_empty() => (w[0], w[1]) = (0, 0),
        (Ty::Str, Datum::Str(s)) => {
            let found = texts.iter().find_map(|(at, len)| {
                let text = unsafe { std::slice::from_raw_parts(*at as *const u8, *len) };
                text.windows(s.len()).position(|part| part == s.as_bytes()).map(|i| at + i)
            });
            match found {
                Some(at) => (w[0], w[1]) = (at as u64, s.len() as u64),
                None => return false,
            }
        }
        (Ty::Option(_), Datum::None) => w[0] = 0,
        (Ty::Option(inner), Datum::Some(x)) => {
            w[0] = 1;
            return write(inner, x, &mut w[1..], texts);
        }
        (Ty::Result(ok, _), Datum::Ok(x)) => {
            w[0] = 0;
            return write(ok, x, &mut w[1..], texts);
        }
        (Ty::Result(_, err), Datum::Err(x)) => {
            w[0] = 1;
            return write(err, x, &mut w[1..], texts);
        }
        (Ty::Tuple(tys), Datum::Tuple(items)) if tys.len() == items.len() => {
            let mut at = 0;
            for (item, x) in tys.iter().zip(items) {
                let from = at;
                at += words(item).unwrap() as usize;
                if !write(item, x, &mut w[from..at], texts) {
                    return false;
                }
            }
        }
        _ => return false,
    }
    true
}

/// 照机器码那一层的约定直接写的外面的函数：交出解释器那一层写不出来的东西。交出哪一种由 [`raw::MODE`] 定。
pub mod raw {
    use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

    pub static MODE: AtomicU64 = AtomicU64::new(0);
    static ELSEWHERE: &str = "abc";

    /// 收一段文字，交一段文字。
    pub extern "sysv64" fn cut(args: *const u64, out: *mut u64) {
        let (at, len) = unsafe { (*args, *args.add(1)) };
        let (a, l) = match MODE.load(Relaxed) {
            // 开头的两个字节。
            0 => (at, len.min(2)),
            // 从第二个字节起的一个字节；头一个字节。
            1 => (at + 1, 1),
            2 => (at, 1),
            // 别处的文字。
            3 => (ELSEWHERE.as_ptr() as u64, 3),
            // 比给它的多一个字节；从前面一个字节开始。
            4 => (at, len + 1),
            5 => (at - 1, 1),
            // 空的，地址是乱的。
            6 => (0xdead_0000, 0),
            7 => (at, 9),
            8 => (at + len, 0),
            // 整段；去掉头一个字节。
            9 => (at, len),
            10 => (at + 1, len - 1),
            11 => (at - 1, len + 1),
            12 => (at + len, 1),
            13 => (at, u64::MAX),
            14 => (0, 1),
            // 什么都不写。
            _ => return,
        };
        unsafe {
            *out = a;
            *out.add(1) = l;
        }
    }

    /// 收 `Option<Str>`，交一段文字：不看标记，标记后面那两个字里是什么就交什么。
    /// 标记说“没有”的时候，那两个字里是探针上一次用这一格时留下的东西。
    pub extern "sysv64" fn stale(args: *const u64, out: *mut u64) {
        unsafe {
            *out = *args.add(1);
            *out.add(1) = *args.add(2);
        }
    }

    /// 收一段文字，交 `Option<Str>`：三个字。
    pub extern "sysv64" fn maybe(args: *const u64, out: *mut u64) {
        let (at, len) = unsafe { (*args, *args.add(1)) };
        let words: [u64; 3] = match MODE.load(Relaxed) {
            // 有：开头的两个字节。
            0 => [1, at, len.min(2)],
            // 有，可是指着别处、比说好的长、比给它的长。
            1 => [1, ELSEWHERE.as_ptr() as u64, 3],
            2 => [1, at, 9],
            3 => [1, at, len + 1],
            // 没有：后面两个字里是什么都行。
            4 => [0, 0xdead_0000, 5],
            5 => [0, ELSEWHERE.as_ptr() as u64, 3],
            _ => [0, at, len + 1],
        };
        unsafe { std::ptr::copy_nonoverlapping(words.as_ptr(), out, 3) }
    }

    /// 交出 `(Bool, Option<Int>, Result<Int, Bool>)`：五个字。
    pub extern "sysv64" fn flags(_: *const u64, out: *mut u64) {
        let words: [u64; 5] = match MODE.load(Relaxed) {
            0 => [1, 1, 5, 0, 7],
            1 => [2, 1, 5, 0, 7],
            2 => [1, 2, 5, 0, 7],
            3 => [1, 1, 5, 2, 7],
            4 => [0, 0, 0xdead, 1, 1],
            5 => [0, 0, 0, 1, 3],
            6 => [0, 0, 0, 0, 3],
            7 => [0, u64::MAX, 0, 0, 0],
            8 => [u64::MAX, 0, 0, 0, 0],
            _ => [0, 0, 0, u64::MAX, 0],
        };
        unsafe { std::ptr::copy_nonoverlapping(words.as_ptr(), out, 5) }
    }
}

/// 栈上、放结果的地方两头事先填的记号：哪里被写过看得出来。
const UNTOUCHED: u64 = 0x5A5A_5A5A_A5A5_A5A5;
/// 说好的栈用量下面再多留这么多个字：真用超了也只是写在这里面，测试能看出来，而不是写坏别的东西。
const SPARE: usize = 8192;

/// 一页内存多大。
const PAGE: usize = 4096;

/// 给探针的一段文字，单独放在一块内存里：前后各挨着一页碰不得的，中间只能读。
/// 探针多读一个字节、往文字里写一个字节，进程当场就死——它碰的只能是给它的那几个字节。
struct Fenced {
    base: *mut u8,
    size: usize,
    at: *const u8,
    len: usize,
}

impl Fenced {
    /// `front`：文字贴着前面那一页放（往前多读一个字节就碰到）；不然贴着后面那一页（往后多读一个就碰到）。
    fn new(bytes: &[u8], front: bool) -> Fenced {
        let room = bytes.len().div_ceil(PAGE).max(1) * PAGE;
        let size = room + 2 * PAGE;
        unsafe {
            let base = os::room(size);
            let at = if front { base.add(PAGE) } else { base.add(PAGE + room - bytes.len()) };
            std::ptr::copy_nonoverlapping(bytes.as_ptr(), at, bytes.len());
            os::fence(base, size, PAGE);
            Fenced { base, size, at, len: bytes.len() }
        }
    }

    fn bytes(&self) -> &[u8] {
        unsafe { std::slice::from_raw_parts(self.at, self.len) }
    }
}

impl Drop for Fenced {
    fn drop(&mut self) {
        unsafe { os::free(self.base, self.size) }
    }
}

/// 装进内存、可以调用的探针。
pub struct Loaded {
    at: *mut u8,
    size: usize,
    pub native: Native,
    /// 各次调用里栈用得最深的一次，字节。
    pub deepest: std::sync::atomic::AtomicU64,
    /// 它用到的外面的函数。装进去的机器码里写着这些的地址，所以一直留着、不挪地方（各自装在盒子里，表长了也不动）。
    #[allow(clippy::vec_box)]
    outside: Vec<Box<Info>>,
}

// 那块内存装好以后只读、只执行，哪条线程调用都一样。
unsafe impl Send for Loaded {}
unsafe impl Sync for Loaded {}

impl Drop for Loaded {
    fn drop(&mut self) {
        unsafe { os::free(self.at, self.size) }
    }
}

impl Loaded {
    pub fn new(native: Native) -> Loaded {
        Loaded::with(native, |name| panic!("没有给外面的函数 {name}"))
    }

    /// 探针用了公理的：`give` 照名字给出外面的函数。
    pub fn with(native: Native, give: impl Fn(&str) -> Outsider) -> Loaded {
        // 换栈的那一小段跟在探针的机器码后面，再后面是每个外面的函数一小段，一起装进去。
        let mut code = native.code.clone();
        code.extend_from_slice(&HOP);
        let mut outside = Vec::new();
        for called in &native.outside {
            let info = Box::new(Info { called: called.clone(), how: give(&called.name), calls: 0.into(), faults: Mutex::new(Vec::new()) });
            let at = code.len();
            code.extend_from_slice(&thunk(&*info as *const Info as u64, bridge as *const () as u64));
            // 探针里调用它的那几处：填上“到那一小段有多远”。它们在同一块内存里，装到哪里都是这个数。
            for site in &called.sites {
                assert_eq!(code[*site - 1..*site + 4], [0xE8, 0, 0, 0, 0], "要填的地方不是一条空着的调用");
                code[*site..*site + 4].copy_from_slice(&((at as i64 - (*site as i64 + 4)) as i32).to_le_bytes());
            }
            outside.push(info);
        }
        Loaded { at: unsafe { os::load(&code) }, size: code.len(), native, deepest: 0.into(), outside }
    }

    /// 外面的函数一共被调用了多少次。
    pub fn outside_calls(&self) -> u64 {
        self.outside.iter().map(|info| info.calls.load(Ordering::Relaxed)).sum()
    }

    /// 调用一次。有结果就读成数据；没有就是它交回来的那个数（[`wye_native::TOO_LONG`]、[`wye_native::BROKEN`]）。
    pub fn call(&self, texts: &[&str]) -> Result<Datum, u64> {
        self.fill(texts).map(|(v, _)| v)
    }

    /// 同上，另外交出它往外面给的缓冲区里写的东西。
    pub fn fill(&self, texts: &[&str]) -> Result<Made, u64> {
        self.fill_at(texts, false)
    }

    /// 同上。每段文字都单独放在两页碰不得的内存中间（[`Fenced`]），`front` 说贴着哪一头。
    pub fn fill_at(&self, texts: &[&str], front: bool) -> Result<Made, u64> {
        let fenced: Vec<Fenced> = texts.iter().map(|t| Fenced::new(t.as_bytes(), front)).collect();
        // 抄过去的还是原来那些字节，所以还是文字。
        let texts: Vec<&str> = fenced.iter().map(|f| unsafe { std::str::from_utf8_unchecked(f.bytes()) }).collect();
        let texts = &texts[..];
        let (status, out, outs) = self.run(&texts.iter().map(|t| [t.as_ptr() as usize, t.len()]).collect::<Vec<_>>());
        let width = self.native.out_words as usize;
        // 没有结果的那一次也读一遍：里面的东西不作数，可是照样得是好好的、没有写到外面去。
        let filled = self.native.outs.iter().zip(&outs).map(|(o, w)| self.filled(o, w, texts)).collect();
        if status != wye_native::OK {
            return Err(status);
        }
        // 帧是清成零以后才用的：交出来的字里，连标记说“没有”、谁也不该看的那几个，也不会是探针进来之前栈上的东西。
        assert!(!out[1..=width].contains(&UNTOUCHED), "交出来的结果里有探针进来之前栈上的东西");
        Ok((self.datum(&self.native.ret, &out[1..=width], texts), filled))
    }

    /// 给它的不一定是文字（调用的一方不守约定）：只看它交回来的那个数，结果不读。
    /// 量的是另一件事——不管给它什么字节，它读的都只是给它的那一段。
    pub fn poke(&self, texts: &[&[u8]], front: bool) -> u64 {
        let fenced: Vec<Fenced> = texts.iter().map(|t| Fenced::new(t, front)).collect();
        self.run(&fenced.iter().map(|f| [f.at as usize, f.len]).collect::<Vec<_>>()).0
    }

    /// 真的调用一次。交出它交回来的那个数、放结果的地方、各个缓冲区（两头各多一个字的记号）。
    fn run(&self, given: &[[usize; 2]]) -> (u64, Vec<u64>, Vec<Vec<u64>>) {
        assert_eq!(given.len(), self.native.params.len());
        // 放结果的地方两头各多留一个字，里面是记号：写到外面去了看得出来。
        let width = self.native.out_words as usize;
        let mut out = vec![UNTOUCHED; width + 2];
        // 外面给的缓冲区也一样，两头各多一个字。里面原来全是记号：个数那个字要是没有清成零，看得出来。
        let mut outs: Vec<Vec<u64>> = self.native.outs.iter().map(|o| vec![UNTOUCHED; o.words as usize + 2]).collect();
        let places: Vec<*mut u64> = outs.iter_mut().map(|o| o[1..].as_mut_ptr()).collect();
        // 探针在一块自己准备的栈上跑，事先填满记号：跑完从底下往上找头一个被写过的字，就知道它用了多深。
        // 说好的用量之外多一个字：调用探针时压的返回地址，那是调用的一方的。
        let promised = self.native.stack as usize / 8 + 1;
        let mut stack = vec![UNTOUCHED; SPARE + promised];
        let hop: extern "sysv64" fn(*const [usize; 2], *mut u64, *const *mut u64, *mut u64, *const u8) -> u64 = unsafe { std::mem::transmute(self.at.add(self.native.code.len())) };
        let status = hop(given.as_ptr(), out[1..].as_mut_ptr(), places.as_ptr(), unsafe { stack.as_mut_ptr().add(stack.len()) }, self.at);
        assert!(out[0] == UNTOUCHED && out[width + 1] == UNTOUCHED, "写到放结果的地方外面去了");
        for info in &self.outside {
            let faults = std::mem::take(&mut *info.faults.lock().unwrap());
            assert!(faults.is_empty(), "{faults:?}");
        }
        let used = stack.len() - stack.iter().position(|w| *w != UNTOUCHED).unwrap_or(stack.len());
        assert!(used <= promised, "栈用了 {} 字节，说好的是最多 {}", used * 8, self.native.stack);
        // 帧是进去就开好、清成零的，所以不管走哪条路，至少用到帧那么深。
        assert!(used as u64 * 8 > self.native.frame, "栈只用了 {} 字节，帧就有 {}", used * 8, self.native.frame);
        // 帧里的每一个字都清过：从栈顶往下，返回地址、存下的寄存器、整个帧，没有一个字还是进来之前的记号。
        // 从栈顶往下：返回地址、存下的 Rbp、帧的各个字。
        let frame = self.native.frame as usize / 8 + 2;
        assert!(!stack[stack.len() - frame..].contains(&UNTOUCHED), "帧里有没清过的字");

        self.deepest.fetch_max((used as u64 - 1) * 8, std::sync::atomic::Ordering::Relaxed);
        (status, out, outs)
    }

    /// 读一个往里写过的缓冲区。没有放东西的地方一个字节都不该动过。
    fn filled(&self, o: &wye_native::Out, w: &[u64], texts: &[&str]) -> Filled {
        let (count, members) = (w[1] as usize, &w[2..w.len() - 1]);
        assert!(w[0] == UNTOUCHED && w[w.len() - 1] == UNTOUCHED, "写到缓冲区 {} 外面去了", o.name);
        assert!(count <= o.max as usize, "缓冲区 {} 的个数是 {count}，最多 {}", o.name, o.max);
        if o.item == Ty::Byte {
            let bytes: Vec<u8> = members.iter().flat_map(|w| w.to_ne_bytes()).collect();
            let rest = UNTOUCHED.to_ne_bytes();
            assert!(bytes.iter().enumerate().skip(count).all(|(i, b)| *b == rest[i % 8]), "缓冲区 {} 没有放东西的地方被写过", o.name);
            return Filled::Bytes(bytes[..count].to_vec());
        }
        let width = words(&o.item).unwrap() as usize;
        assert!(members[count * width..].iter().all(|w| *w == UNTOUCHED), "缓冲区 {} 没有放东西的地方被写过", o.name);
        assert!(!members[..count * width].contains(&UNTOUCHED), "写进缓冲区 {} 的成员里有探针进来之前栈上的东西", o.name);
        Filled::Items((0..count).map(|i| self.datum(&o.item, &members[i * width..(i + 1) * width], texts)).collect())
    }

    fn datum(&self, ty: &Ty, w: &[u64], texts: &[&str]) -> Datum {
        match ty {
            Ty::Int => Datum::Int(w[0] as i64),
            Ty::Bool => {
                assert!(w[0] <= 1, "布尔值只能是 0 或 1");
                Datum::Bool(w[0] == 1)
            }
            Ty::Str => {
                let (at, len) = (w[0] as usize, w[1] as usize);
                // 交出来的文字只能是给它的文字里的一截，或者写在它自己的机器码后面的。
                let within = |start: usize, size: usize| at >= start && len <= size && at - start <= size - len;
                assert!(texts.iter().any(|t| within(t.as_ptr() as usize, t.len())) || within(self.at as usize, self.native.code.len()), "交出来的文字指到别处去了");
                let bytes = unsafe { std::slice::from_raw_parts(at as *const u8, len) };
                Datum::Str(String::from_utf8(bytes.to_vec()).expect("交出来的文字切在了一个字的中间"))
            }
            Ty::Unit => Datum::Tuple(Vec::new()),
            Ty::Option(inner) => match w[0] {
                0 => Datum::None,
                1 => Datum::Some(Box::new(self.datum(inner, &w[1..], texts))),
                other => panic!("Option 的标记是 {other}"),
            },
            Ty::Result(ok, err) => match w[0] {
                0 => Datum::Ok(Box::new(self.datum(ok, &w[1..], texts))),
                1 => Datum::Err(Box::new(self.datum(err, &w[1..], texts))),
                other => panic!("Result 的标记是 {other}"),
            },
            Ty::Tuple(items) => {
                let mut at = 0;
                Datum::Tuple(
                    items
                        .iter()
                        .map(|item| {
                            let from = at;
                            at += words(item).unwrap() as usize;
                            self.datum(item, &w[from..at], texts)
                        })
                        .collect(),
                )
            }
            Ty::Def(def) => {
                let tagged = def.variants().len() > 1;
                let k = if tagged { w[0] as usize } else { 0 };
                let v = def.variants().get(k).unwrap_or_else(|| panic!("{} 的标记是 {k}", def.name()));
                let mut at = usize::from(tagged);
                let items = v.fields.iter().map(|field| {
                    let from = at;
                    at += words(field).unwrap() as usize;
                    self.datum(field, &w[from..at], texts)
                });
                Datum::Form(k as u32, items.collect())
            }
            other => panic!("探针交不出 {other}"),
        }
    }
}
