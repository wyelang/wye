//! 核对和执行都是递归的，深度有上限（`pack::MAX_NEST`），但调用方的栈有多大管不着。
//! 所以在一条自己开的、大小已知的线程上干活。`tests/stack.rs` 卡着：最深的程序在四分之一大小的栈上也跑得完。

/// 干活的线程的栈大小。只是预留地址空间，用到多少才真占多少。
pub const STACK: usize = 16 << 20;

/// 在一条栈大小为 [`STACK`] 的线程上跑 `work`，等它跑完。开不了线程时给出原因。
pub fn on_own_stack<T: Send>(work: impl FnOnce() -> T + Send) -> Result<T, String> {
    with_stack(STACK, work)
}

/// 同 [`on_own_stack`]，栈大小自己给。测试用它来量余量。
pub fn with_stack<T: Send>(bytes: usize, work: impl FnOnce() -> T + Send) -> Result<T, String> {
    std::thread::scope(|scope| {
        let spawned = std::thread::Builder::new().name("chitin".into()).stack_size(bytes).spawn_scoped(scope, work);
        match spawned.map_err(|e| format!("开不了干活的线程：{e}"))?.join() {
            Ok(out) => Ok(out),
            // 里面崩了（只有开着 unwind 的构建才走得到这里）：原样往外抛，不要吞掉。
            Err(panic) => std::panic::resume_unwind(panic),
        }
    })
}
