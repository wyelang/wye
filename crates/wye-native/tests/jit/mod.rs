//! 把机器码装进一块能执行的内存里，真的调用它，再把结果读成解释器给的那种数据。
//!
//! `unsafe` 只在这里：装载别人写的机器码本来就没法是安全的。后端自己（`src/`）一处也没有。

#![allow(unsafe_code, dead_code)]

use chitin_run::Datum;
use wye_core::ty::Ty;
use wye_native::{words, Native};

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
}

/// 调用探针之前先换一块栈，出来再换回去。照 System V 的约定收四个参数：各段文字、放结果的地方、探针的入口、新栈的顶。
///
/// ```text
/// push rbx; mov rbx, rsp; mov rsp, rcx; call rdx; mov rsp, rbx; pop rbx; ret
/// ```
const HOP: [u8; 14] = [0x53, 0x48, 0x89, 0xE3, 0x48, 0x89, 0xCC, 0xFF, 0xD2, 0x48, 0x89, 0xDC, 0x5B, 0xC3];
/// 栈上、放结果的地方两头事先填的记号：哪里被写过看得出来。
const UNTOUCHED: u64 = 0x5A5A_5A5A_A5A5_A5A5;
/// 说好的栈用量下面再多留这么多个字：真用超了也只是写在这里面，测试能看出来，而不是写坏别的东西。
const SPARE: usize = 8192;

/// 装进内存、可以调用的探针。
pub struct Loaded {
    at: *mut u8,
    size: usize,
    pub native: Native,
    /// 各次调用里栈用得最深的一次，字节。
    pub deepest: std::sync::atomic::AtomicU64,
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
        // 换栈的那一小段跟在探针的机器码后面，一起装进去。
        let mut code = native.code.clone();
        code.extend_from_slice(&HOP);
        Loaded { at: unsafe { os::load(&code) }, size: code.len(), native, deepest: 0.into() }
    }

    /// 调用一次。有结果就读成数据；没有就是它交回来的那个数（[`wye_native::TOO_LONG`]、[`wye_native::BROKEN`]）。
    pub fn call(&self, texts: &[&str]) -> Result<Datum, u64> {
        assert_eq!(texts.len(), self.native.params.len());
        let given: Vec<[usize; 2]> = texts.iter().map(|t| [t.as_ptr() as usize, t.len()]).collect();
        // 放结果的地方两头各多留一个字，里面是记号：写到外面去了看得出来。
        let width = self.native.out_words as usize;
        let mut out = vec![UNTOUCHED; width + 2];
        // 探针在一块自己准备的栈上跑，事先填满记号：跑完从底下往上找头一个被写过的字，就知道它用了多深。
        // 说好的用量之外多一个字：调用探针时压的返回地址，那是调用的一方的。
        let promised = self.native.stack as usize / 8 + 1;
        let mut stack = vec![UNTOUCHED; SPARE + promised];
        let hop: extern "sysv64" fn(*const [usize; 2], *mut u64, *const u8, *mut u64) -> u64 = unsafe { std::mem::transmute(self.at.add(self.native.code.len())) };
        let status = hop(given.as_ptr(), out[1..].as_mut_ptr(), self.at, unsafe { stack.as_mut_ptr().add(stack.len()) });
        assert!(out[0] == UNTOUCHED && out[width + 1] == UNTOUCHED, "写到放结果的地方外面去了");
        let used = stack.len() - stack.iter().position(|w| *w != UNTOUCHED).unwrap_or(stack.len());
        assert!(used <= promised, "栈用了 {} 字节，说好的是最多 {}", used * 8, self.native.stack);
        // 帧是进去就开好、清成零的，所以不管走哪条路，至少用到帧那么深。
        assert!(used as u64 * 8 > self.native.frame, "栈只用了 {} 字节，帧就有 {}", used * 8, self.native.frame);
        self.deepest.fetch_max((used as u64 - 1) * 8, std::sync::atomic::Ordering::Relaxed);
        if status != wye_native::OK {
            return Err(status);
        }
        Ok(self.datum(&self.native.ret, &out[1..=width], texts))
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
            other => panic!("探针交不出 {other}"),
        }
    }
}
