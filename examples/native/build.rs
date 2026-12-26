//! 探针的机器码在 `WYE_OBJECT` 指的那个文件里（`wye native … -o` 出来的）：原样交给链接器。

fn main() {
    println!("cargo:rerun-if-env-changed=WYE_OBJECT");
    let Ok(object) = std::env::var("WYE_OBJECT") else {
        panic!("先出机器码：wye native <探针.wye>... -o probes.o，再把 WYE_OBJECT 设成那个文件的完整路径");
    };
    println!("cargo:rerun-if-changed={object}");
    println!("cargo:rustc-link-arg={object}");
}
