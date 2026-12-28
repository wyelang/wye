//! 嵌套到上限的程序，36 种写法。前端和几丁、解释器的栈测试共用。

const PASS: &str = "Finding::pass()";

/// 带函数的那一种里，每个函数里面套几层。
const INSIDE: usize = 5;

/// 一串自己定义的类型，一个套着前一个：`W0` 带一个数，`Wk` 带着 `W(k-1)`（`wrapped` 时中间再隔一层 `Option`）。
/// 写在 check 的后面。
fn chain_of_types(n: usize, wrapped: bool) -> String {
    let inner = |k: usize| if wrapped { format!("Option<W{}>", k - 1) } else { format!("W{}", k - 1) };
    (0..n).map(|k| format!(" enum W{k} {{ End, More({}) }}", if k == 0 { "Int".to_string() } else { inner(k) })).collect()
}

pub fn shape(name: &str, n: usize) -> String {
    let mut types = String::new();
    let body = match name {
        // n 个函数一个调用一个，每个里面都套着几层：语法上不深，把调用展开以后却一直深到程序包的上限。
        // 预算那一层、几丁、解释器都要顺着调用一路走进去。函数写在 check 的后面。
        // "contract" 是同一串函数，最上面那个带着契约：它是单独核对的，那一遍要顺着下面不带契约的一路走进去。
        "fn" | "contract" => {
            let (open, close) = ("(match !(1 > 0) { _ => { if true { 0 } else { -(".repeat(INSIDE), ") } } })".repeat(INSIDE));
            let ensures = |k: usize| if name == "contract" && k + 1 == n { " ensures result >= -1 && result <= 1" } else { "" };
            let funcs: String = (0..n).map(|k| format!(" fn f{k}() -> Int{} {{ {open}{}{close} }}", ensures(k), if k == 0 { "1".to_string() } else { format!("f{}()", k - 1) })).collect();
            return format!("check t() -> Finding budget steps 100_000 total {{ if f{}() > 0 {{ }} {PASS} }}{funcs}", n - 1);
        }
        // 又是同一串函数，每个都把缓冲区接着借给下一个，最里面那个往里加：执行的一方要顺着“借的是谁的”一路找回去。
        "lend" => {
            let (open, close) = ("(match !(1 > 0) { _ => { if false { 9 } else { 0 + (".repeat(INSIDE), ") } } })".repeat(INSIDE));
            let funcs: String = (0..n).map(|k| format!(" fn f{k}(xs: &mut [Int; max 4]) -> Int {{ {open}{}{close} }}", if k == 0 { "{ if xs.len() < 4 { xs.push(1); } xs.len() }".to_string() } else { format!("f{}(&mut xs)", k - 1) })).collect();
            return format!("probe t(line: Str max 1) -> Int budget steps 100_000, bytes 2K total {{ let mut xs: [Int; max 4] = []; if line.is_empty() {{ }} if f{}(&mut xs) == xs.len() {{ xs.len() }} else {{ 0 }} }}{funcs}", n - 1);
        }
        // 同一串函数写成泛型的，每往下一层类型多包一层：类型检查要照着越来越深的类型一份份出下去，
        // 出来的还是 n 个一个调用一个的普通函数。
        "generic" => {
            let (open, close) = ("(match !(1 > 0) { _ => { if true { 0 } else { -(".repeat(INSIDE), ") } } })".repeat(INSIDE));
            let funcs: String = (0..n).map(|k| format!(" fn f{k}<T>(x: T) -> Int {{ {open}{}{close} }}", if k == 0 { "{ let _ = x; 1 }".to_string() } else { format!("f{}(Some(x))", k - 1) })).collect();
            return format!("check t() -> Finding budget steps 100_000 total {{ if f{}(1) > 0 {{ }} {PASS} }}{funcs}", n - 1);
        }
        "paren" => format!("let a = {}1{}; if a > 0 {{ }} {PASS}", "(".repeat(n), ")".repeat(n)),
        "block" => format!("{}{} {PASS}", "{".repeat(n), "}".repeat(n)),
        "not" => format!("let a = {}true; if a {{ }} {PASS}", "!".repeat(n)),
        "chain" => format!("let a = \"x\"{}; if a.is_empty() {{ }} {PASS}", ".trim()".repeat(n)),
        "sum" => format!("let a = 1{}; if a > 0 {{ }} {PASS}", " + 1".repeat(n)),
        "type" => format!("let a: {}Int{} = None; match a {{ None => {PASS}, _ => {PASS} }}", "Option<".repeat(n), ">".repeat(n)),
        "some" => format!("let a = {}1{}; match a {{ {}_{} => {PASS}, _ => {PASS} }}", "Some(".repeat(n), ")".repeat(n), "Some(".repeat(n), ")".repeat(n)),
        // 漏了情况的 match：穷尽检查要一层层钻进去，再把漏掉的那个值拼出来。
        "gap" => format!("let a = {}1{}; match a {{ {}1{} => {PASS} }}", "Some(".repeat(n), ")".repeat(n), "Some(".repeat(n), ")".repeat(n)),
        "tuple" => format!("let a = {}1{}; let {}_{} = a; {PASS}", "(".repeat(n), ", 1)".repeat(n), "(".repeat(n), ", _)".repeat(n)),
        "if" => format!("{}{} {PASS}", "if true { ".repeat(n), "}".repeat(n)),
        "ifelse" => format!("let a = {}1{}; if a > 0 {{ }} {PASS}", "if true { 0 } else { ".repeat(n), "}".repeat(n)),
        "match" => format!("{}{PASS}{}", "match 1 { _ => ".repeat(n), " }".repeat(n)),
        "for" => format!("{}{} {PASS}", "for _ in 0..1 { ".repeat(n), "}".repeat(n)),
        "letelse" => format!("{}return {PASS};{} }}; {PASS}", "let Some(_) = \"7\".parse_int() else { ".repeat(n), format!(" }}; return {PASS};").repeat(n - 1)),
        // 各种嵌套混在一起，每一层都走最长的那条路。
        "mixed" => format!("let a = {}1{}; if a > 0 {{ }} {PASS}", "(match !(1 > 0) { _ => { if true { 0 } else { -(".repeat(n), ") } } })".repeat(n)),
        // 一层套一层的调用，最里面碰一次系统：权限检查要一路走到底才找得到它。
        "call" => format!("let a = {}fs::exists(\"/etc/shadow\"){}; match a {{ None => {PASS}, _ => {PASS} }}", "Some(".repeat(n), ")".repeat(n)),
        // 一行里再切、切出来的再切：预算那一层要一层层把账摊回去。空的文字最多切出一段，所以步数不会爆。
        "lines" => {
            let open: String = (0..n).map(|i| format!("for a{} in a{i}.lines() {{ ", i + 1)).collect();
            format!("let a0 = \"\"; {open}if a{n}.is_empty() {{ }} {} {PASS}", "}".repeat(n))
        }
        // 条件里一层套一层的“非”：预算那一层要钻进去看它限制了哪个变量。
        "cond" => format!("let a = 1; if {}(a > 0) {{ }} {PASS}", "!".repeat(n)),
        // 一层套一层的判断，每一层都把同一个变量再收窄一次。
        "narrow" => format!("let a = 1; {}{} {PASS}", "if a > 0 { ".repeat(n), "}".repeat(n)),
        // 一行包一层：语法上不深，类型却一直深到上限（64 层）。顺着类型往里走的递归都在这里量。
        "lets" => format!("let a0 = 1; {}match a{n} {{ _ => {PASS} }}", (1..=n).map(|i| format!("let a{i} = Some(a{}); ", i - 1)).collect::<String>()),
        // 两个数之间的关系藏在一层套一层的“非”后面：记关系的时候要钻进去，找理由、核对理由的时候要用到它。
        // “非”要是偶数个，条件才还是原来的意思。
        "rel" => format!(
            "let Some(a) = \"7\".parse_int() else {{ return {PASS}; }}; let Some(b) = \"9\".parse_int() else {{ return {PASS}; }}; if a < 0 || a > 9 {{ return {PASS}; }} if {}(b < a || b > a + 9) {{ return {PASS}; }} for _ in a..b {{ }} {PASS}",
            "!".repeat(n - n % 2)
        ),
        // 下标里套下标：数组里只有一个 0，取出来的还是 0，可以接着当下标。预算那一层每一层都要核对不越界。
        "index" => format!("let a = [0]; let b = {}0{}; if b > 0 {{ }} {PASS}", "a[".repeat(n), "]".repeat(n)),
        // 一层套一层地取文字的第一个字节，每一层都先看够不够长（`&&` 的右边靠左边）：每一层带一条说下标的理由，
        // 找的一侧要一层层钻进去找，核对的一侧要带着越摞越高的关系一层层核对进去。
        "byte" => format!("let a = \"a\"; let b = {}0{}; if b > 0 {{ }} {PASS}", "(if a.len() > 0 && a[0] == ".repeat(n), " { 1 } else { 0 })".repeat(n)),
        // 数组的成员是一个块，块里又造一个数组：每一层一个数组、一个变量。
        "array" => format!("let a = {}[1]{}; if a[0] > 0 {{ }} {PASS}", "[{ let a = ".repeat(n), "; a[0] }]".repeat(n)),
        // 一层套一层的循环，最里面一个数到 1 就不再加的计数器，加它的有两处（光看范围它可能到 2），用它的那个除法也在最里面：
        // 每一层循环都得有自己的不变式，里面那层的靠外面那层的才进得去；两处赋值各带着“每一层的不变式过了这一句还成立”。
        // 找的一侧要一层层找出来，核对的一侧要一层层核对进去、再一层层把“转一圈”对回来。
        "counter" => format!("let mut c = 0; {}if 100 / (2 - c) > 0 {{ }} if c < 1 {{ c += 1; }} if c < 1 {{ c += 1; }} {} {PASS}", "for _ in 0..1 { ".repeat(n), "}".repeat(n)),
        // 一项修复，动作写在一层套一层的判断最里面：权限那一层要一路走到底才数得清它只有一处、不在循环里。
        "fix" => {
            let act = "match fs::tighten(\"/etc/a\") { Ok(Some(c)) => { return Outcome::done(c, \"d\"); } Ok(None) => { return Outcome::nothing(\"n\"); } Err(_) => { return Outcome::failed(\"f\"); } }";
            return format!("fix t() -> Outcome tightens \"/etc/a\" budget steps 100_000 total {{ {}{act}{} Outcome::nothing(\"n\") }}", "if true { ".repeat(n - 1), " }".repeat(n - 1));
        }
        // 一项修复，手里拿着一份回执，一层套一层地走进分支、判断、循环、花括号里，在最里面交代它：
        // “每条路上恰好交代一次”的那一遍（前端一份、几丁一份）要带着它一路走到底，再一层层把各条路对回来。
        "receipt" => {
            let (open, close) = ("match 1 { _ => { if true { for _ in 0..1 { { ".repeat(n), " } } } } }".repeat(n));
            return format!("fix t() -> Outcome tightens \"/etc/a\" budget steps 100_000 total {{ let Ok(Some(c)) = fs::tighten(\"/etc/a\") else {{ return Outcome::nothing(\"n\"); }}; {open}return Outcome::done(c, \"d\");{close} Outcome::reverted(c, \"r\") }}");
        }
        // 一个探针，手里一个缓冲区，先放进去一个；然后一层套一层：没满就再加一个、进一层循环。最里面取第 0 个。
        // 每一层循环里都有往里加的，进循环之前知道的“里面至少有一个”到循环里就不算数了——每一层都得有自己的不变式，
        // 每一句 push 都要带着“外面每一层的不变式过了这一句还成立”。分岔的地方还要把跟着缓冲区挪过的关系一层层对回来。
        "buffer" => {
            let (open, close) = ("if xs.len() < 64 { xs.push(1); for _ in 0..1 { ".repeat(n), "} } ".repeat(n));
            return format!("probe t(line: Str max 1) -> Int budget steps 100_000, bytes 2K total {{ let mut xs: [Int; max 64] = []; xs.push(line.len()); {open}if xs[0] > 0 {{ return 1; }} {close}xs.len() }}");
        }
        // 一个调用自己的函数，调用自己的那一处在一层套一层的最里面，四十五层同时在跑：核对的时候函数体只走一遍，
        // 执行的时候四十五份摞在一起，一直摞到“执行起来最多套几层”的上限跟前。每一份都真的走到最里面。
        "recur" => {
            let (open, close) = ("(match !(1 > 0) { _ => { if true { ".repeat(n), " } else { 0 } } })".repeat(n));
            return format!("probe t(line: Str max 1) -> Int budget steps 100_000 total {{ if line.is_empty() {{ 0 }} else {{ down(44) }} }} fn down(depth: Int) -> Int requires depth >= 0 && depth <= 44 decreases depth calls 45 else 0 {{ if depth <= 0 {{ return 1; }} {open}down(depth - 1){close} }}");
        }
        // 自己定义的类型：造一个值、里面再造一个、取成员、拆开，一层套一层。语法上一直深到上限。
        "own" => {
            types = " enum Kind { Nil, Num(Int) } struct Pair { left: Int, right: Int }".to_string();
            format!("let a = {}1{}; if a > 0 {{ }} {PASS}", "match Kind::Num(Pair { left: 0, right: ".repeat(n), " }.right) { Kind::Num(v) => v, Kind::Nil => 0 }".repeat(n))
        }
        // n 个类型一个套一个，中间都隔着一层 Option：值是一行包一层造出来的（语法上不深），再用一个模式一路拆到底。
        // 顺着类型表往里走的递归（多宽、占多少、穷尽检查）都在这里量。
        "defs" => {
            types = chain_of_types(n, true);
            let lets: String = (1..n).map(|k| format!("let a{k} = W{k}::More(Some(a{})); ", k - 1)).collect();
            let open: String = (1..n).rev().map(|k| format!("W{k}::More(Some(")).collect();
            format!("let a0 = W0::More(1); {lets}match a{} {{ {open}W0::More(_){} => {PASS}, _ => {PASS} }}", n - 1, "))".repeat(n - 1))
        }
        // 同样一串类型（不隔 Option），match 漏了情况：穷尽检查要顺着自己定义的类型一层层钻进去，再把漏掉的那个值拼出来。
        "owngap" => {
            types = chain_of_types(n, false);
            let open: String = (0..n).rev().map(|k| format!("W{k}::More(")).collect();
            format!("let a = {open}1{}; match a {{ {open}1{} => {PASS} }}", ")".repeat(n), ")".repeat(n))
        }
        other => panic!("{other}"),
    };
    let grants = if name == "call" { "stats \"/etc/shadow\" " } else { "" };
    // 用了数组的要写内存预算。
    let bytes = if matches!(name, "index" | "array") { ", bytes 2K" } else { "" };
    format!("check t() -> Finding {grants}budget steps 100_000{bytes} total {{ {body} }}{types}")
}

pub const SHAPES: [&str; 36] = ["lend", "recur", "buffer", "own", "defs", "owngap", "fix", "receipt", "counter", "byte", "index", "array", "rel", "fn", "generic", "contract", "lets", "paren", "block", "not", "chain", "sum", "type", "some", "gap", "tuple", "if", "ifelse", "match", "for", "letelse", "mixed", "call", "lines", "cond", "narrow"];

/// 这种形状最深能写到几层（再深就被“太深了”拒掉）。
pub fn deepest(name: &str) -> usize {
    // 这一种不是被语法的嵌套上限拦住的，是被类型的层数上限拦住的：a63 的类型是 64 层。
    if name == "lets" {
        assert!(wye_types::check_source(&shape(name, wye_core::ty::MAX_TY_DEPTH)).unwrap_err().msg.contains("类型太大了"));
        return wye_core::ty::MAX_TY_DEPTH - 1;
    }
    // 这两种是被“最多定义几个类型”拦住的；隔着 Option 的那一种还可能先碰到模式的嵌套上限，能写几个算几个。
    if name == "defs" || name == "owngap" {
        let most = wye_core::ty::MAX_TYPES;
        let why = wye_types::check_source(&shape(name, most + 1)).unwrap_err().msg;
        assert!(why.contains("最多定义") || (name == "defs" && why.contains("太深")), "{name}: {why}");
        let fits = |n: usize| !matches!(wye_types::check_source(&shape(name, n)), Err(d) if d.msg.contains("太深") || d.msg.contains("太大"));
        let deepest = (1..=most).rev().find(|&n| fits(n)).unwrap();
        assert!(deepest >= 24, "{name}: 只能写 {deepest} 个");
        return deepest;
    }
    // 这一种是被“展开以后套得太深”拦住的：最多能写几个函数。
    if name == "fn" || name == "contract" || name == "generic" || name == "lend" {
        let why = |n: usize| wye_types::check_source(&shape(name, n)).err().map(|d| d.msg).filter(|m| m.contains("太深"));
        let deepest = (1..30).rev().find(|&n| why(n).is_none()).unwrap();
        assert!(why(deepest + 1).is_some_and(|m| m.contains("展开以后套得太深")) && deepest >= 4, "{name}: {deepest}");
        return deepest;
    }
    // 这一种可能先碰到语法的嵌套上限，也可能先碰到“执行起来最多套几层”：能写几层算几层，但要离后一个上限不远。
    if name == "recur" {
        let deep = |n: usize| wye_types::check_source(&shape(name, n)).ok().map(|p| wye_core::expand::check(&p).unwrap().deep);
        let deepest = (1..70).rev().find(|&n| deep(n).is_some()).unwrap();
        let reached = deep(deepest).unwrap();
        assert!(reached > 7 * wye_core::pack::MAX_NEST, "只套到 {reached} 层");
        return deepest;
    }
    let too_deep = |n: usize| matches!(wye_syntax::parse(&shape(name, n)), Err(d) if d.msg.contains("太深了"));
    assert!(too_deep(70), "{name}: 70 层居然没有被拒");
    let deepest = (1..70).rev().find(|&n| !too_deep(n)).unwrap();
    assert!(deepest >= 5, "{name}: 只能写 {deepest} 层");
    deepest
}
