//! 照着语法随机造程序。解释器的差分测试造检查，`wye-rust` 的造探针。

pub struct Rng(pub u64);

impl Rng {
    pub fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0 >> 11) % n as u64) as usize
    }
    pub fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }
    fn pick<'a>(&mut self, items: &[&'a str]) -> &'a str {
        items[self.below(items.len())]
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum T {
    Int,
    Bool,
    Str,
    OptInt,
    OptStr,
    OptPair,
    Pair,
    Lines,
    Ports,
    Procs,
    Listener,
    Proc,
    /// 一个目录下的文件；其中一个；它的内容。
    Files,
    File,
    Content,
    /// 数组：成员是文字的，成员是整数的。最多几个各不相同，所以只从变量里拿，不拿两个去合。
    Strs,
    Nums,
}

struct Var {
    name: String,
    ty: T,
    mutable: bool,
    used: bool,
    /// 从文件里解析出来的数，什么都可能：直接拿来算会被拒，所以少用。
    wild: bool,
}

/// 程序自己定义的一个函数：名字，各个参数的类型，交出来的类型，被调用过没有。
struct Helper {
    name: String,
    params: Vec<T>,
    ret: T,
    called: bool,
    /// 契约里写了两个参数之间的关系的话，是第几个和第几个：调用的时候多半照着给。
    tied: Option<(usize, usize)>,
}

/// 能进出函数、能由探针交出来的类型，和它们的写法。
const DATA: [(T, &str); 7] = [(T::Int, "Int"), (T::Bool, "Bool"), (T::Str, "Str"), (T::OptInt, "Option<Int>"), (T::OptStr, "Option<Str>"), (T::OptPair, "Option<(Str, Str)>"), (T::Pair, "(Str, Int)")];

pub const FILES: [&str; 3] = ["/etc/a", "/etc/b", "/etc/c"];
pub const DIR: &str = "/etc/d/";

/// 造一个程序。保证语法、类型、权限都对；预算那一层可能会拒（算术可能溢出、圈数没有上界、契约里的关系守不住）。
pub struct Gen {
    rng: Rng,
    /// 正在造的函数保证了结果和参数的关系的话，多半守得住的几种交法。
    answers: Vec<String>,
    /// 造的是探针的话，它交出来的是什么。
    probe: Option<T>,
    /// 已经造好的函数：后面的代码可以调用它们。
    helpers: Vec<Helper>,
    vars: Vec<Var>,
    count: usize,
    loops: u32,
    reads: [bool; 3],
    stats: [bool; 3],
    dir: bool,
    ports: bool,
    procs: bool,
    /// 造的是修复的话：它给的是修复的结论，程序体里（不在循环里、不在函数里）对这几个文件各动一次手。
    fix: bool,
    tightens: [bool; 3],
}

impl Gen {
    fn fresh(&mut self) -> String {
        self.count += 1;
        format!("v{}", self.count)
    }

    fn declare(&mut self, name: &str, ty: T, mutable: bool, wild: bool) {
        self.vars.push(Var { name: name.into(), ty, mutable, used: false, wild });
    }

    fn var(&mut self, ty: T) -> Option<String> {
        let tame = !self.rng.chance(5);
        let found: Vec<usize> = (0..self.vars.len()).filter(|i| self.vars[*i].ty == ty && !(tame && self.vars[*i].wild)).collect();
        if found.is_empty() {
            return None;
        }
        // 偏向刚声明的。
        let back = self.rng.below(found.len()).min(self.rng.below(found.len()));
        let v = &mut self.vars[found[found.len() - 1 - back]];
        v.used = true;
        Some(v.name.clone())
    }

    fn has(&self, ty: T) -> bool {
        self.vars.iter().any(|v| v.ty == ty)
    }

    /// 一个不会变、范围也不离谱的整数变量：拿它能写出“这两个数差多少”。
    fn steady(&mut self) -> Option<String> {
        let found: Vec<usize> = (0..self.vars.len()).filter(|i| self.vars[*i].ty == T::Int && !self.vars[*i].mutable && !self.vars[*i].wild).collect();
        if found.is_empty() {
            return None;
        }
        let v = &mut self.vars[found[self.rng.below(found.len())]];
        v.used = true;
        Some(v.name.clone())
    }

    fn text(&mut self) -> String {
        let t = self.rng.pick(&["", ":", " ", ",", "a", "ab", "::", "\\n", "yes", "PermitRootLogin", "0", "17", "x:y:z", "a a a", "一二", "=", "a,b,,c", "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"]);
        format!("\"{t}\"")
    }

    /// 一个给出 `ty` 的表达式。
    fn expr(&mut self, ty: T, depth: u32) -> String {
        if matches!(ty, T::Strs | T::Nums) {
            return self.var(ty).unwrap_or_default();
        }
        if depth == 0 || self.rng.chance(35) {
            if let Some(v) = self.var(ty) {
                return v;
            }
        }
        let d = depth.saturating_sub(1);
        // 有交出这种类型的函数：调用它。
        if depth > 0 && !self.helpers.is_empty() && self.rng.chance(15) {
            let found: Vec<usize> = (0..self.helpers.len()).filter(|k| self.helpers[*k].ret == ty).collect();
            if !found.is_empty() {
                let k = found[self.rng.below(found.len())];
                return self.invoke(k, d.min(2));
            }
        }
        // 任何类型都可以套一层 if 或者块。
        if depth > 0 && self.rng.chance(6) {
            return match self.rng.below(3) {
                0 => format!("if {} {{ {} }} else {{ {} }}", self.expr(T::Bool, d), self.expr(ty, d), self.expr(ty, d)),
                1 => format!("{{ {} }}", self.expr(ty, d)),
                _ => format!("match {} {{ {} => {}, _ => {} }}", self.expr(T::Str, d), self.text(), self.expr(ty, d), self.expr(ty, d)),
            };
        }
        match ty {
            T::Int => match self.rng.below(if depth == 0 { 1 } else { 11 }) {
                8 if self.has(T::Strs) || self.has(T::Nums) => {
                    let ty = if self.has(T::Strs) && (!self.has(T::Nums) || self.rng.chance(60)) { T::Strs } else { T::Nums };
                    format!("{}.len()", self.expr(ty, 0))
                }
                9 if self.has(T::Nums) => {
                    let (a, k) = (self.expr(T::Nums, 0), self.rng.pick(&["0", "1", "3"]));
                    format!("(if {a}.len() > {k} {{ {a}[{k}] }} else {{ 0 }})")
                }
                1 => format!("({} {} {})", self.expr(T::Int, d), self.rng.pick(&["+", "-", "&", "|"]), self.expr(T::Int, d)),
                2 => format!("({} {} {})", self.expr(T::Int, d), self.rng.pick(&["/", "%", "*"]), self.rng.pick(&["2", "3", "10", "-7"])),
                3 => format!("(-{})", self.expr(T::Int, d)),
                4 if self.has(T::Listener) => format!("{}.port", self.expr(T::Listener, 0)),
                5 if self.has(T::Proc) => format!("{}.pid", self.expr(T::Proc, 0)),
                6 => {
                    let v = self.fresh();
                    format!("match {} {{ Some({v}) if {v} >= 0 && {v} <= 40 => {v}, Some(3 | -4) => 1, _ => 2 }}", self.expr(T::OptInt, d))
                }
                7 if self.probe.is_none() => {
                    let (f, v) = (self.file(true), self.fresh());
                    format!("match fs::mode(\"{f}\") {{ Ok({v}) => {v} & 0o777, Err(FsError::NotFound) => 0, Err(_) => 1 }}")
                }
                _ => self.rng.pick(&["0", "1", "2", "7", "13", "100", "0o644"]).to_string(),
            },
            T::Bool => match self.rng.below(if depth == 0 { 1 } else { 14 }) {
                // `&&`、`||` 右边靠左边才算得过去的：下标、除数。十回里有一回方向是反的，该被拒。
                10 | 11 if self.has(T::Strs) || self.has(T::Nums) => {
                    let ty = if self.has(T::Strs) && (!self.has(T::Nums) || self.rng.chance(60)) { T::Strs } else { T::Nums };
                    let (a, k) = (self.expr(ty, 0), self.rng.pick(&["0", "1", "2", "5"]));
                    let other = self.expr(if ty == T::Strs { T::Str } else { T::Int }, d.min(1));
                    let (and, or) = if self.rng.chance(10) { ("||", "&&") } else { ("&&", "||") };
                    match self.rng.below(3) {
                        0 => format!("({a}.len() > {k} {and} {a}[{k}] == {other})"),
                        1 => format!("({k} >= {a}.len() {or} {a}[{k}] != {other})"),
                        _ => format!("(!({a}.len() <= {k}) {and} ({a}[{k}] == {other} {and} {a}[0] == {other}))"),
                    }
                }
                12 | 13 => match self.steady() {
                    Some(n) => {
                        let (and, or) = if self.rng.chance(10) { ("||", "&&") } else { ("&&", "||") };
                        match self.rng.below(3) {
                            0 => format!("({n} > 0 {and} (100 / {n}) > 1)"),
                            1 => format!("({n} >= 0 {or} (7 % {n}) == 0)"),
                            _ => format!("(({n} < -2 {or} {n} > 5) {and} (1000 / {n}) != 3)"),
                        }
                    }
                    None => "true".into(),
                },
                1 => format!("({} {} {})", self.expr(T::Int, d), self.rng.pick(&["<", "<=", ">", ">=", "==", "!="]), self.expr(T::Int, d)),
                2 => format!("({} {} {})", self.expr(T::Bool, d), self.rng.pick(&["&&", "||", "==", "!="]), self.expr(T::Bool, d)),
                3 => format!("(!{})", self.expr(T::Bool, d)),
                4 | 5 => format!("({}).{}({})", self.expr(T::Str, d), self.rng.pick(&["starts_with", "ends_with", "contains", "eq_ignore_case"]), self.expr(T::Str, d)),
                6 => format!("({}).is_empty()", self.expr(T::Str, d)),
                7 => format!("({} {} {})", self.expr(T::Str, d), self.rng.pick(&["==", "!="]), self.expr(T::Str, d)),
                8 if self.probe.is_none() => format!("fs::exists(\"{}\")", self.file(true)),
                9 if self.has(T::Listener) => format!("{}.loopback()", self.expr(T::Listener, 0)),
                _ => self.rng.pick(&["true", "false"]).to_string(),
            },
            T::Str => match self.rng.below(if depth == 0 { 1 } else { 7 }) {
                5 if self.has(T::Strs) => {
                    let (a, k) = (self.expr(T::Strs, 0), self.rng.pick(&["0", "1", "6"]));
                    format!("(if {k} < {a}.len() {{ {a}[{k}] }} else {{ \"\" }})")
                }
                1 | 2 => format!("({}).trim()", self.expr(T::Str, d)),
                3 if self.has(T::Listener) => format!("{}.process", self.expr(T::Listener, 0)),
                4 if self.has(T::Proc) => format!("{}.name", self.expr(T::Proc, 0)),
                _ => self.text(),
            },
            T::OptInt => format!("({}).parse_int()", self.expr(T::Str, d)),
            T::OptStr => match self.rng.below(2) {
                0 => format!("({}).nth({})", self.expr(T::Lines, d), self.expr(T::Int, d.min(1))),
                _ => format!("({}).strip_prefix({})", self.expr(T::Str, d), self.expr(T::Str, d.min(1))),
            },
            T::OptPair => format!("({}).split_once({})", self.expr(T::Str, d), self.expr(T::Str, d.min(1))),
            T::Pair => format!("({}, {})", self.expr(T::Str, d), self.expr(T::Int, d)),
            T::Lines => match self.rng.below(2) {
                0 => format!("({}).lines()", self.expr(T::Str, d)),
                _ => format!("({}).split({})", self.expr(T::Str, d), self.expr(T::Str, d.min(1))),
            },
            T::Ports => {
                self.ports = true;
                "host::listeners()".into()
            }
            T::Procs => {
                self.procs = true;
                "host::procs()".into()
            }
            // 只能从表里来；没有的话由调用方避开。
            T::Listener | T::Proc | T::Files | T::File | T::Content | T::Strs | T::Nums => self.var(ty).unwrap_or_default(),
        }
    }

    /// 调用第 `k` 个函数。
    fn invoke(&mut self, k: usize, depth: u32) -> String {
        self.helpers[k].called = true;
        let (name, params) = (self.helpers[k].name.clone(), self.helpers[k].params.clone());
        // 契约里写了两个参数的关系：多半给两个看得出关系的（同一个变量和它加上一点），少数随便给。
        let mut tied: Vec<(usize, String)> = Vec::new();
        if let Some((a, b)) = self.helpers[k].tied {
            if self.rng.chance(75) {
                let more = self.rng.pick(&["0", "1", "3", "5", "50"]);
                let steady = if self.rng.chance(80) { self.steady() } else { None };
                tied = match steady {
                    Some(v) => vec![(b, format!("({v} + {more})")), (a, v)],
                    None => {
                        let (x, y) = [("1", "7"), ("0", "0"), ("2", "3"), ("7", "1")][self.rng.below(4)];
                        vec![(a, x.into()), (b, y.into())]
                    }
                };
            }
        }
        let mut args = Vec::new();
        for (i, ty) in params.iter().enumerate() {
            args.push(match tied.iter().find(|t| t.0 == i) {
                Some((_, given)) => given.clone(),
                None => self.expr(*ty, depth),
            });
        }
        format!("{name}({})", args.join(", "))
    }

    /// 造几个函数，给出它们各自的源文本。纯计算：不碰系统、不下结论；后造的可以调用先造的。
    fn helpers(&mut self) -> Vec<String> {
        let mut out = Vec::new();
        if self.rng.chance(50) {
            return out;
        }
        for k in 0..1 + self.rng.below(3) {
            let (ret, ret_text) = DATA[self.rng.below(DATA.len())];
            // 带不带契约。带的话：有文字的参数写明最长多少，整数参数多半给个范围，交出整数的有时给个保证。
            // 范围和长度大多给得宽（调用的地方给什么都行），少数给得窄——那样的程序两边都该拒。
            let contracted = self.rng.chance(45);
            // 每个参数：名字，类型，类型的写法（带着 max），是不是什么数都可能。
            let mut params: Vec<(String, T, String, bool)> = Vec::new();
            let mut requires: Vec<String> = Vec::new();
            // 有的带契约的函数头两个参数一定是整数：它们之间才写得出关系。
            let pair = contracted && self.rng.chance(40);
            for i in 0..if pair { 2 + self.rng.below(2) } else { self.rng.below(4) } {
                let (v, (ty, text)) = (self.fresh(), DATA[if pair && i < 2 { 0 } else { self.rng.below(DATA.len()) }]);
                let (mut text, mut wild) = (text.to_string(), false);
                if contracted && matches!(ty, T::Str | T::OptStr | T::OptPair | T::Pair) {
                    text = format!("{text} max {}", self.rng.pick(&["1M", "1M", "1M", "4K", "4K", "4K", "2000", "2000", "200", "65", "1"]));
                }
                if contracted && ty == T::Int {
                    if self.rng.chance(70) {
                        let form = self.rng.pick(&["V >= -1000000000 && V <= 1000000000", "-1000000000 <= V && 1000000000 >= V", "V > -70000 && V < 70000", "V >= 0 && V <= 64", "V <= 100000", "V >= -3", "V == 7"]);
                        requires.push(form.replace('V', &v));
                    } else {
                        // 没有要求的整数什么都可能：直接拿来算会被拒，所以少用。
                        wild = true;
                    }
                }
                params.push((v, ty, text, wild));
            }
            // 两个整数参数之间的关系，结果和参数之间的关系：只看各自的范围是核对不了的。
            let ints: Vec<usize> = (0..params.len()).filter(|i| params[*i].1 == T::Int).collect();
            let tied = (contracted && ints.len() >= 2 && self.rng.chance(60)).then(|| (ints[0], ints[1]));
            if let Some((a, b)) = tied {
                let form = self.rng.pick(&["A <= B", "A <= B", "A < B", "A + 3 <= B", "A <= B && B - A <= 50", "A == B", "2 * A <= B + B", "A - B < 1"]);
                requires.push(form.replace('A', &params[a].0).replace('B', &params[b].0));
            }
            let mut contract = if requires.is_empty() { String::new() } else { format!(" requires {}", requires.join(" && ")) };
            let mut answers = Vec::new();
            if contracted && ret == T::Int && !ints.is_empty() && self.rng.chance(45) {
                let (a, b) = (params[ints[0]].0.clone(), params[*ints.last().unwrap()].0.clone());
                let form = self.rng.pick(&["result >= A", "result == A", "result >= A && result <= A + 10", "result - A <= 5 && A <= result", "result >= A && result <= B", "A <= result && result <= 1000000000000", "result <= B"]);
                contract += &format!(" ensures {}", form.replace('A', &a).replace('B', &b));
                answers = vec![a.clone(), a.clone(), b.clone(), format!("({a} + 1)"), format!("if {a} < {b} {{ {a} }} else {{ {b} }}"), format!("({a} + ({b} - {a}))")];
            } else if contracted && ret == T::Int && self.rng.chance(50) {
                contract += self.rng.pick(&[" ensures result >= -1000000000000 && result <= 1000000000000", " ensures result >= -1000000000000 && result <= 1000000000000", " ensures result >= -1000000000000 && result <= 1000000000000", " ensures -70000 < result && result < 70000", " ensures result >= 0 && result <= 100", " ensures result <= 5000"]);
            }
            // 函数体里只看得到参数；和探针一样，最后交出一个值，`return` 也交这种值。
            self.probe = Some(ret);
            self.answers = answers;
            params.iter().for_each(|(v, ty, _, wild)| self.declare(v, *ty, false, *wild));
            let mut body = String::new();
            for _ in 0..self.rng.below(4) {
                body += &self.stmt(2);
            }
            let last = self.finding();
            body += &self.close(0);
            self.probe = None;
            self.answers.clear();
            let list: Vec<String> = params.iter().map(|(v, _, text, _)| format!("{v}: {text}")).collect();
            out.push(format!("fn f{k}({}) -> {ret_text}{contract} {{ {body}{last} }} ", list.join(", ")));
            self.helpers.push(Helper { name: format!("f{k}"), params: params.iter().map(|p| p.1).collect(), ret, called: false, tied });
        }
        out
    }

    /// 还没有被调用过的函数，各调用一次（写了不用是不许的）。
    fn call_the_rest(&mut self) -> String {
        let mut out = String::new();
        for k in (0..self.helpers.len()).rev() {
            if !self.helpers[k].called {
                let (call, v, ty) = (self.invoke(k, 2), self.fresh(), self.helpers[k].ret);
                self.declare(&v, ty, false, false);
                out += &format!("let {v} = {call}; ");
            }
        }
        out
    }

    /// 函数写在前面还是后面都行。
    fn place(&mut self, helpers: String, main: String) -> String {
        if self.rng.chance(50) { format!("{helpers}{main}") } else { format!("{main} {helpers}") }
    }

    fn file(&mut self, stat: bool) -> &'static str {
        let i = self.rng.below(FILES.len());
        *(if stat { &mut self.stats[i] } else { &mut self.reads[i] }) = true;
        FILES[i]
    }

    fn leave(&mut self) -> String {
        match self.rng.below(if self.loops > 0 { 6 } else { 2 }) {
            2 | 3 => "continue;".into(),
            4 => "break;".into(),
            _ => format!("return {};", self.finding()),
        }
    }

    /// 最后要交出来的东西。
    fn finding(&mut self) -> String {
        if !self.answers.is_empty() && self.rng.chance(85) {
            return self.answers[self.rng.below(self.answers.len())].clone();
        }
        if let Some(ty) = self.probe {
            return self.expr(ty, 2);
        }
        if self.fix {
            return self.rng.pick(&["Outcome::done(\"甲\")", "Outcome::done(\"丁\")", "Outcome::nothing(\"乙\")", "Outcome::failed(\"丙\")"]).into();
        }
        self.rng.pick(&["Finding::pass()", "Finding::hit(\"甲\")", "Finding::hit(\"乙\")", "Finding::skipped(\"丙\")"]).into()
    }

    /// 对第 i 个文件动一次手。只在程序体的最外面一层叫它：每个文件一处，不在循环里。
    fn act(&mut self, i: usize) -> String {
        let f = FILES[i];
        self.tightens[i] = true;
        match self.rng.below(5) {
            // 改不了就离开；改了没有，留在一个变量里。
            0 | 1 => {
                let (v, bail) = (self.fresh(), self.finding());
                self.declare(&v, T::Bool, false, false);
                format!("let Ok({v}) = fs::tighten(\"{f}\") else {{ return {bail}; }}; ")
            }
            // 三种结果各走各的；改不了有时接着往下走。
            2 => {
                let bail = if self.rng.chance(70) { format!("return {};", self.finding()) } else { String::new() };
                format!("match fs::tighten(\"{f}\") {{ Ok(true) => {{}}, Ok(false) => {{}}, Err(_) => {{ {bail} }} }} ")
            }
            // 有条件才动手：这一次执行里可能根本没做。
            3 => {
                let (c, bail) = (self.expr(T::Bool, 2), self.finding());
                format!("if {c} {{ match fs::tighten(\"{f}\") {{ Ok(_) => {{}}, Err(_) => {{ return {bail}; }} }} }} ")
            }
            // 改不了当成没改。
            _ => {
                let v = self.fresh();
                self.declare(&v, T::Bool, false, false);
                format!("let {v} = match fs::tighten(\"{f}\") {{ Ok(changed) => changed, Err(_) => false }}; ")
            }
        }
    }

    /// 一对花括号里的几句话。里面声明的变量，出去之前保证都用过。
    fn block(&mut self, depth: u32) -> String {
        let mark = self.vars.len();
        let mut out = String::from("{ ");
        for _ in 0..self.rng.below(4) {
            out += &self.stmt(depth);
        }
        out += &self.close(mark);
        if self.rng.chance(15) {
            out += &self.leave();
        }
        out + " }"
    }

    fn close(&mut self, mark: usize) -> String {
        let mut out = String::new();
        for v in self.vars.split_off(mark).into_iter().filter(|v| !v.used) {
            let n = &v.name;
            out += &match v.ty {
                T::Int => format!("if {n} == 5 {{ }} "),
                T::Bool => format!("if {n} {{ }} "),
                T::Str => format!("if {n}.is_empty() {{ }} "),
                T::OptInt | T::OptStr | T::OptPair => format!("match {n} {{ Some(_) => {{}}, None => {{}} }} "),
                T::Pair => format!("let (_, _) = {n}; "),
                T::File => format!("let (_, _) = {n}; "),
                T::Content => format!("match {n} {{ Ok(_) => {{}}, Err(_) => {{}} }} "),
                T::Lines | T::Ports | T::Procs | T::Files | T::Strs | T::Nums => format!("for _ in {n} {{ }} "),
                T::Listener => format!("if {n}.loopback() {{ }} "),
                T::Proc => format!("if {n}.pid > 1 {{ }} "),
            };
        }
        out
    }

    fn stmt(&mut self, depth: u32) -> String {
        const TYPES: [T; 10] = [T::Int, T::Int, T::Bool, T::Str, T::Str, T::Lines, T::OptStr, T::Pair, T::OptPair, T::OptInt];
        let d = depth.saturating_sub(1);
        match self.rng.below(if depth == 0 { 4 } else { 26 }) {
            19 => self.related(d),
            21 | 22 => {
                // 收成数组。多出来就是 None。
                let (e, v, bail) = (self.expr(T::Lines, 2), self.fresh(), self.leave());
                let max = self.rng.pick(&["1", "2", "3", "8", "8", "64", "256"]);
                if self.rng.chance(20) {
                    // 两条路各收一回，合起来再拆。
                    let (c, other, o) = (self.expr(T::Bool, 1), self.expr(T::Lines, 2), self.fresh());
                    self.declare(&v, T::Strs, false, false);
                    return format!("let {o} = if {c} {{ ({e}).collect(max: {max}) }} else {{ ({other}).collect(max: {max}) }}; let Some({v}) = {o} else {{ {bail} }}; ");
                }
                self.declare(&v, T::Strs, false, false);
                format!("let Some({v}) = ({e}).collect(max: {max}) else {{ {bail} }}; ")
            }
            23 => {
                // 直接写出来的数组；有时两条路各写一个，个数一样。
                let ty = if self.rng.chance(60) { T::Strs } else { T::Nums };
                let item = if ty == T::Strs { T::Str } else { T::Int };
                let (n, v) = (1 + self.rng.below(4), self.fresh());
                let written = |g: &mut Gen| format!("[{}]", (0..n).map(|_| g.expr(item, 1)).collect::<Vec<_>>().join(", "));
                let e = if self.rng.chance(25) {
                    let c = self.expr(T::Bool, 1);
                    format!("if {c} {{ {} }} else {{ {} }}", written(self), written(self))
                } else {
                    written(self)
                };
                self.declare(&v, ty, false, false);
                format!("let {v} = {e}; ")
            }
            24 | 25 if self.has(T::Strs) || self.has(T::Nums) => self.indexed(d),
            20 => {
                // 从一个数走到它加上一点：两头的范围可以很宽，圈数只有那一点。
                let Some(lo) = self.steady() else { return String::new() };
                let (v, more) = (self.fresh(), self.rng.pick(&["0", "1", "5", "33"]));
                self.looped(&v, T::Int, &format!("{lo}..({lo} + {more})"), d)
            }
            0 | 1 => {
                let ty = TYPES[self.rng.below(TYPES.len())];
                let (e, v) = (self.expr(ty, 3), self.fresh());
                self.declare(&v, ty, false, false);
                format!("let {v} = {e}; ")
            }
            2 => {
                let ty = [T::Int, T::Str, T::Bool, T::Lines][self.rng.below(4)];
                let (e, v) = (self.expr(ty, 2), self.fresh());
                self.declare(&v, ty, true, false);
                format!("let mut {v} = {e}; ")
            }
            3 | 4 => {
                let all: Vec<(String, T)> = self.vars.iter().filter(|v| v.mutable).map(|v| (v.name.clone(), v.ty)).collect();
                if all.is_empty() {
                    return String::new();
                }
                let (v, ty) = all[self.rng.below(all.len())].clone();
                if ty == T::Int && self.rng.chance(80) {
                    format!("{v} {} {}; ", self.rng.pick(&["+=", "+=", "-="]), self.expr(T::Int, 1))
                } else {
                    format!("{v} = {}; ", self.expr(ty, 2))
                }
            }
            5 | 6 => {
                let (e, v) = (self.expr(T::Bool, 3), self.block(d));
                if self.rng.chance(40) { format!("if {e} {v} else {} ", self.block(d)) } else { format!("if {e} {v} ") }
            }
            7 => {
                // 从文字里来的数：先限住再用。
                let (e, v, bail) = (self.expr(T::OptInt, 2), self.fresh(), self.leave());
                let (lo, hi) = (self.rng.pick(&["0", "1", "-3"]), self.rng.pick(&["9", "20", "64"]));
                let guarded = self.rng.chance(85);
                self.declare(&v, T::Int, false, !guarded);
                let guard = if guarded { format!("if {v} < {lo} || {hi} < {v} {{ {} }} ", self.leave()) } else { String::new() };
                format!("let Some({v}) = {e} else {{ {bail} }}; {guard}")
            }
            8 => {
                let (e, bail) = (self.expr(T::OptPair, 2), self.leave());
                let (a, b) = (self.fresh(), self.fresh());
                self.declare(&a, T::Str, false, false);
                self.declare(&b, T::Str, false, false);
                format!("let Some(({a}, {b})) = {e} else {{ {bail} }}; ")
            }
            9 if self.probe.is_none() => {
                let (f, v, bail) = (self.file(false), self.fresh(), self.leave());
                let max = self.rng.pick(&["1", "63", "64", "65", "200", "1K", "2000"]);
                self.declare(&v, T::Str, false, false);
                format!("let Ok({v}) = fs::read(\"{f}\", max: {max}) else {{ {bail} }}; ")
            }
            14 if self.probe.is_none() => {
                self.dir = true;
                let (v, bail) = (self.fresh(), self.leave());
                let max = self.rng.pick(&["1", "64", "200", "1K", "2000", "4K"]);
                self.declare(&v, T::Files, false, false);
                format!("let Ok({v}) = fs::read_dir(\"{DIR}\", max: {max}) else {{ {bail} }}; ")
            }
            15 | 16 if self.has(T::Files) => {
                let (e, v) = (self.expr(T::Files, 1), self.fresh());
                match self.rng.below(4) {
                    0 => self.looped(&v, T::File, &e, d),
                    1 => {
                        let (n, bail) = (self.expr(T::Int, 1), self.leave());
                        self.declare(&v, T::File, false, false);
                        format!("let Some({v}) = ({e}).nth({n}) else {{ {bail} }}; ")
                    }
                    2 => {
                        let mutable = self.rng.chance(50);
                        self.declare(&v, T::Files, mutable, false);
                        format!("let {}{v} = {e}; ", if mutable { "mut " } else { "" })
                    }
                    _ => {
                        let c = self.fresh();
                        self.looped_over(&[(&v, T::Str), (&c, T::Content)], &e, d, false)
                    }
                }
            }
            17 if self.has(T::File) => {
                let (e, a, b) = (self.expr(T::File, 1), self.fresh(), self.fresh());
                self.declare(&a, T::Str, false, false);
                self.declare(&b, T::Content, false, false);
                format!("let ({a}, {b}) = {e}; ")
            }
            17 | 18 if self.has(T::Content) => {
                let (e, v, bail) = (self.expr(T::Content, 1), self.fresh(), self.leave());
                self.declare(&v, T::Str, false, false);
                format!("let Ok({v}) = {e} else {{ {bail} }}; ")
            }
            10 => {
                let (v, hi) = (self.fresh(), self.expr(T::Int, 1));
                let lo = self.rng.pick(&["0", "0", "-2", "3"]);
                self.looped(&v, T::Int, &format!("{lo}..{hi}"), d)
            }
            _ => {
                let (ty, item) = [(T::Lines, T::Str), (T::Lines, T::Str), (T::Lines, T::Str), (T::Ports, T::Listener), (T::Procs, T::Proc)][self.rng.below(if self.probe.is_none() { 5 } else { 3 })];
                let (e, v) = (self.expr(ty, 2), self.fresh());
                self.looped(&v, item, &e, d)
            }
        }
    }

    /// 拿一个数组来用：按下标取（先看够不够长的、不看的、下标是算出来的）、一个一个走、按下标走。
    /// 不看就取、下标走过了头的那几种，除非长度本来就知道，两边都该拒。
    fn indexed(&mut self, depth: u32) -> String {
        let ty = if self.has(T::Strs) && (!self.has(T::Nums) || self.rng.chance(60)) { T::Strs } else { T::Nums };
        let item = if ty == T::Strs { T::Str } else { T::Int };
        let a = self.expr(ty, 0);
        let k = self.rng.pick(&["0", "0", "1", "2", "7", "255", "256"]);
        let x = self.fresh();
        match self.rng.below(12) {
            0..=2 => {
                let bail = self.leave();
                self.declare(&x, item, false, false);
                format!("if {a}.len() <= {k} {{ {bail} }} let {x} = {a}[{k}]; ")
            }
            // 长度先放进变量里：要靠“这个变量就是它的长度”。
            3 | 4 => {
                let (n, bail) = (self.fresh(), self.leave());
                self.declare(&x, item, false, false);
                format!("let {n} = {a}.len(); if {n} < {k} + 1 {{ {bail} }} let {x} = {a}[{k}]; ")
            }
            5 => {
                self.declare(&x, item, false, false);
                format!("let {x} = {a}[{k}]; ")
            }
            6 => {
                let i = self.expr(T::Int, 1);
                self.declare(&x, item, false, false);
                format!("let {x} = {a}[{i}]; ")
            }
            7 => self.looped(&x, item, &a, depth),
            _ => {
                let i = self.fresh();
                let (from, to) = [("0", ""), ("0", ""), ("0", ""), ("1", ""), ("0", " - 1"), ("0", " + 1"), ("-1", "")][self.rng.below(7)];
                let at = [i.clone(), i.clone(), i.clone(), format!("{i} + 1"), format!("{a}.len() - 1 - {i}"), format!("{i} - 1")][self.rng.below(6)].clone();
                let mark = self.vars.len();
                self.vars.push(Var { name: i.clone(), ty: T::Int, mutable: false, used: true, wild: false });
                self.declare(&x, item, false, false);
                self.loops += 1;
                let body = self.block(depth);
                self.loops -= 1;
                let rest = self.close(mark);
                format!("for {i} in {from}..{a}.len(){to} {{ let {x} = {a}[{at}]; {rest}{} ", &body[2..])
            }
        }
    }

    /// 两个从文字里来的数：各自的范围很宽（有时根本没有），彼此却差不了多少。
    /// 后面拿它们走循环、算差：只看各自的范围算不出来，得靠“这个不比那个大多少”。
    fn related(&mut self, depth: u32) -> String {
        let (ea, eb) = (self.expr(T::OptInt, 2), self.expr(T::OptInt, 2));
        let (a, b) = (self.fresh(), self.fresh());
        let mut out = format!("let Some({a}) = {ea} else {{ {} }}; let Some({b}) = {eb} else {{ {} }}; ", self.leave(), self.leave());
        // 多数限在十亿以内；有的宽到两个一减就可能溢出；少数不限。
        let most = ["", "6000000000000000000", "6000000000000000000", "1000000000", "1000000000", "1000000000", "1000000000", "70000"][self.rng.below(8)];
        let wild = most.is_empty() || most.starts_with('6');
        if !most.is_empty() {
            out += &format!("if {a} < -{most} || {a} > {most} {{ {} }} ", self.leave());
        }
        let k = self.rng.pick(&["0", "1", "20", "64", "1000"]);
        out += &match self.rng.below(8) {
            0..=2 => format!("if {b} < {a} || {b} > {a} + {k} {{ {} }} ", self.leave()),
            3 => format!("if {a} > {b} {{ {} }} if {b} >= {a} + {k} + 1 {{ {} }} ", self.leave(), self.leave()),
            4 => format!("if {b} < {a} {{ {} }} if {b} - {k} > {a} {{ {} }} ", self.leave(), self.leave()),
            5 => format!("if !({a} <= {b} && {b} <= {k} + {a}) {{ {} }} ", self.leave()),
            6 => format!("if {a} != {b} {{ {} }} ", self.leave()),
            // 只说了一头：差多少是不知道的。
            _ => format!("if {b} < {a} {{ {} }} ", self.leave()),
        };
        self.declare(&a, T::Int, false, wild);
        self.declare(&b, T::Int, false, true);
        let v = self.fresh();
        out + &match self.rng.below(6) {
            0 | 1 => self.looped_over(&[(&v, T::Int)], &format!("{a}..{b}"), depth, true),
            2 => {
                self.declare(&v, T::Int, false, false);
                format!("let {v} = {b} - {a}; ")
            }
            3 => self.looped(&v, T::Int, &format!("0..({b} - {a})"), depth),
            4 => {
                self.declare(&v, T::Int, false, false);
                format!("let {v} = {a} - {b} + 7; ")
            }
            _ => String::new(),
        }
    }

    fn looped(&mut self, v: &str, item: T, over: &str, depth: u32) -> String {
        self.looped_over(&[(v, item)], over, depth, false)
    }

    fn looped_over(&mut self, vars: &[(&str, T)], over: &str, depth: u32, wild: bool) -> String {
        let mark = self.vars.len();
        vars.iter().for_each(|(v, item)| self.declare(v, *item, false, wild));
        let names: Vec<&str> = vars.iter().map(|(v, _)| *v).collect();
        let v = if let [one] = names[..] { one.to_string() } else { format!("({})", names.join(", ")) };
        self.loops += 1;
        let body = self.block(depth);
        self.loops -= 1;
        let rest = self.close(mark);
        // 没用过的循环变量，在循环体的最前面用一下。
        format!("for {v} in {over} {{ {rest}{} ", &body[2..])
    }

    fn new(seed: u64) -> Gen {
        let mut g = Gen { probe: None, answers: Vec::new(), helpers: Vec::new(), rng: Rng(seed | 1), vars: Vec::new(), count: 0, loops: 0, reads: [false; 3], stats: [false; 3], dir: false, ports: false, procs: false, fix: false, tightens: [false; 3] };
        (0..20).for_each(|_| _ = g.rng.below(2));
        g
    }

    /// 一个探针：两段文字进去，`name` 当名字。各最长多少字节也给出来。
    #[allow(dead_code)]
    pub fn probe(seed: u64, name: &str) -> (String, [usize; 2]) {
        let mut g = Gen::new(seed);
        let helpers = g.helpers();
        let (ty, ret) = DATA[g.rng.below(DATA.len())];
        let max = [0; 2].map(|_| [1, 3, 64, 65, 200][g.rng.below(5)]);
        g.probe = Some(ty);
        g.declare("p", T::Str, false, false);
        g.declare("q", T::Str, false, false);
        let mut body = String::new();
        for _ in 0..2 + g.rng.below(5) {
            body += &g.stmt(3);
        }
        body += &g.call_the_rest();
        let last = g.finding();
        body += &g.close(0);
        let main = format!("probe {name}(p: Str max {}, q: Str max {}) -> {ret} budget steps 1 total {{ {body}{last} }}", max[0], max[1]);
        (g.place(helpers.concat(), main), max)
    }

    #[allow(dead_code)]
    pub fn program(seed: u64) -> String {
        let mut g = Gen::new(seed);
        let helpers = g.helpers();
        let main = g.check();
        g.place(helpers.concat(), main)
    }

    /// 同一个程序的两种写法：函数都写在程序文件里的（和 [`Gen::program`] 给的一字不差），和把函数分到几个模块里的。
    /// 后一种给出（各个模块的名字和源文本，程序文件）。没有造出函数的时候模块是空的，两种写法一样。
    ///
    /// 函数照造出来的先后切成几段，前面的每一段是一个模块（`m0`、`m1`……），最后一段有时留在程序文件里。
    /// 后造的只调用先造的，所以引入都是往前指的；每个文件只引入它真的调用了的。
    #[allow(dead_code)]
    pub fn split(seed: u64) -> (String, Vec<(String, String)>, String) {
        let mut g = Gen::new(seed);
        let helpers = g.helpers();
        let main = g.check();
        let flat = g.place(helpers.concat(), main.clone());
        // 每个函数放在第几段。
        let mut group = Vec::new();
        for k in 0..helpers.len() {
            let last = group.last().copied().unwrap_or(0);
            group.push(if k > 0 && g.rng.chance(40) { last + 1 } else { last });
        }
        let groups = group.last().map_or(0, |g| g + 1);
        // 最后一段留不留在程序文件里。
        let modules = if groups > 0 && g.rng.chance(40) { groups - 1 } else { groups };
        let text_of = |i: usize| -> String { (0..helpers.len()).filter(|k| group[*k] == i).map(|k| helpers[k].as_str()).collect() };
        // 这段文字调用了前面哪些模块里的哪些函数。
        let uses = |text: &str, before: usize| -> String {
            (0..before)
                .filter_map(|j| {
                    let names: Vec<String> = (0..helpers.len()).filter(|k| group[*k] == j && text.contains(&format!("f{k}("))).map(|k| format!("f{k}")).collect();
                    (!names.is_empty()).then(|| format!("use m{j}::{{{}}};\n", names.join(", ")))
                })
                .collect()
        };
        let files = (0..modules).map(|i| (format!("m{i}"), format!("{}{}", uses(&text_of(i), i), text_of(i)))).collect();
        let own = if modules < groups { g.place(text_of(modules), main) } else { main };
        (flat, files, format!("{}{own}", uses(&own, modules)))
    }

    /// 一项检查的源文本；前面造的函数都会被调用到。八个里有一个是修复：对一到三个文件各动一次手，夹在别的话中间。
    fn check(&mut self) -> String {
        let g = self;
        let mut body = String::new();
        g.fix = g.rng.chance(12);
        let count = 2 + g.rng.below(5);
        // 第 i 个文件的那一次动手，排在第几句话前面（排到最后的放在所有话后面）。
        let mut acts: Vec<(usize, usize)> = Vec::new();
        if g.fix {
            let first = g.rng.below(FILES.len());
            for k in 0..1 + g.rng.below(FILES.len()) {
                acts.push(((first + k) % FILES.len(), g.rng.below(count + 1)));
            }
        }
        for at in 0..=count {
            for (i, _) in acts.clone().into_iter().filter(|(_, when)| *when == at) {
                body += &g.act(i);
            }
            if at < count {
                body += &g.stmt(3);
            }
        }
        body += &g.call_the_rest();
        body += &g.close(0);
        body += &g.finding();
        let mut contract = String::new();
        for (i, f) in FILES.iter().enumerate() {
            match (g.reads[i], g.stats[i]) {
                (true, _) => contract += &format!("reads \"{f}\" "),
                (false, true) => contract += &format!("stats \"{f}\" "),
                _ => {}
            }
        }
        if g.dir {
            contract += &format!("reads \"{DIR}\" ");
        }
        contract += if g.ports { "sees ports " } else { "" };
        contract += if g.procs { "sees procs " } else { "" };
        if g.fix {
            let tightens: Vec<String> = FILES.iter().enumerate().filter(|(i, _)| g.tightens[*i]).map(|(_, f)| format!("\"{f}\"")).collect();
            return format!("fix t() -> Outcome {contract}tightens {} budget steps 1 total {{ {body} }}", tightens.join(", "));
        }
        format!("check t() -> Finding {contract}budget steps 1 total {{ {body} }}")
    }
}
