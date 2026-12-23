//! 解析和检查都是递归的，递归要用栈。深度有上限（`MAX_DEPTH`），可是调用方的栈有多大我们管不着：
//! Windows 主线程只有 1 MB，而没开优化的构建里，嵌套到上限要用掉将近 1.5 MB。
//!
//! 所以不借调用方的栈：入口函数都在一条自己开的、大小已知的线程上干活。
//! “深度上限 × 每层用量 < 栈大小”这笔账由 `tests/stack.rs` 卡着——它在只有四分之一大小的栈上跑最深的程序。

use std::cell::Cell;

use crate::diag::Diag;
use crate::span::Span;

/// 干活的线程的栈大小。只是预留地址空间，用到多少才真占多少。
pub const STACK: usize = 16 << 20;

thread_local! {
    /// 这条线程是不是已经是我们自己开的那条。是的话直接跑，不再套一层。
    static OURS: Cell<bool> = const { Cell::new(false) };
}

/// 在一条栈大小为 [`STACK`] 的线程上跑 `work`，等它跑完。已经在这样的线程上时直接跑。
pub fn on_own_stack<T: Send>(work: impl FnOnce() -> Result<T, Diag> + Send) -> Result<T, Diag> {
    with_stack(STACK, work)
}

/// 同 [`on_own_stack`]，栈大小自己给。测试用它来量余量。
pub fn with_stack<T: Send>(bytes: usize, work: impl FnOnce() -> Result<T, Diag> + Send) -> Result<T, Diag> {
    if OURS.with(Cell::get) {
        return work();
    }
    std::thread::scope(|scope| {
        let spawned = std::thread::Builder::new().name("wye".into()).stack_size(bytes).spawn_scoped(scope, || {
            OURS.with(|ours| ours.set(true));
            work()
        });
        match spawned {
            Ok(handle) => match handle.join() {
                Ok(result) => result,
                // 里面崩了（只有开着 unwind 的构建才走得到这里）：原样往外抛，不要吞掉。
                Err(panic) => std::panic::resume_unwind(panic),
            },
            Err(e) => Err(Diag::new(Span::new(0, 0), format!("开不了干活的线程：{e}")).hint("这是运行环境的问题，不是这段程序的问题")),
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn work_runs_on_another_thread_once() {
        let here = std::thread::current().id();
        let (outer, inner) = on_own_stack(|| {
            let outer = std::thread::current().id();
            // 里面再套一层：还是同一条线程。
            let inner = on_own_stack(|| Ok(std::thread::current().id()))?;
            Ok((outer, inner))
        })
        .unwrap();
        assert_ne!(here, outer);
        assert_eq!(outer, inner);
        // 出来以后，调用方的线程没有被记成“自己的”。
        assert_ne!(on_own_stack(|| Ok(std::thread::current().id())).unwrap(), here);
        // 借用调用方的数据没问题；报错原样传出来。
        let text = String::from("abc");
        assert_eq!(on_own_stack(|| Ok(text.len())).unwrap(), 3);
        assert_eq!(on_own_stack::<()>(|| Err(Diag::new(Span::new(1, 2), "x"))).unwrap_err().msg, "x");
    }
}
