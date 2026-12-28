//! 语法：把记号读成语法树。手写的递归下降，遇到第一个错误就停。
//!
//! 只报一个错，是因为读报错的多半是模型：给它一个准确的错，比给它一串连带出来的错有用。

use crate::ast::*;
use crate::diag::Diag;
use crate::lexer::{lex, Tok, Token};
use crate::span::Span;

/// 源文件的大小上限。一项检查用不着更长；也免得有人喂一个巨大的文件进来。
pub const MAX_SOURCE: usize = 64 * 1024;
/// 语法树的深度上限：括号、块、模式、类型每套一层算一层，一连串的运算符或方法调用每接一个也算一层
/// （`a + b + c + …` 和 `x.f().g().…` 读出来是一层套一层的）。
/// 解析器和后面几层都是递归的，不设上限的话一长串 `(((((` 或 `1+1+1+…` 就能把栈撑爆。
pub const MAX_DEPTH: u32 = 64;

/// 探针的一个参数、带契约的函数的一个参数，最长这么多字节。和 `wye_core::cost::MAX_INPUT` 一样（测试卡着）。
pub const MAX_INPUT: u64 = 1 << 20;

/// 调用自己的函数头上 `calls N` 的 N 最大这么大。和 `wye_core::rules::MAX_RECUR_CALLS` 一样（测试卡着）。
pub const MAX_RECUR_CALLS: u64 = 1 << 20;

/// 一个泛型函数最多这么多个类型参数。
pub const MAX_TPARAMS: usize = 4;

/// 函数怎么收一个借来的缓冲区。
const LENT_PARAM: &str = "收缓冲区的参数写成 nodes: &mut [Int; max 4096]，调用的地方写 add(&mut nodes, …)";
/// 探针怎么往外面给的缓冲区里写。
const OUT_PARAM: &str = "往外交一串东西的探针，多收一个缓冲区：probe lex(src: Str max 64K, out: &mut [Byte; max 1M]) -> 类型。它一进来是空的，跑完以后里面有什么就交出什么";
/// 契约里现在能写的词。
const CONTRACT_WORDS: &str = "reads、stats、sees、budget、total";
/// 修复的契约里多一个词。
const FIX_WORDS: &str = "tightens、demotes、reads、stats、sees、budget、total";

/// 解析一个程序：一项 check（或者一个探针），加上它用到的函数。在自己开的栈上跑（见 [`crate::stack`]），调用方的栈有多大都不会崩。
pub fn parse(text: &str) -> Result<File, Diag> {
    crate::stack::on_own_stack(|| parse_on_this_stack(text))
}

/// 就在当前线程的栈上解析。嵌套到上限要用掉一两 MB 的栈，只有确定栈够大时才直接用它。
pub fn parse_on_this_stack(text: &str) -> Result<File, Diag> {
    match top(text, 0, Want::Program)? {
        Parsed::Program(file) => Ok(file),
        Parsed::Module(_) => unreachable!("要的是程序"),
    }
}

/// 解析一个模块：只有函数的文件。`name` 是它的名字（文件名去掉 `.wye`）。
pub fn parse_module(name: &str, text: &str) -> Result<Module, Diag> {
    crate::stack::on_own_stack(|| parse_module_on_this_stack(name, text, 0))
}

/// 同上，就在当前线程的栈上。`base` 是这个文件排在数轴上的哪里（见 [`crate::span::Sources`]）：读出来的位置都从它数起。
pub fn parse_module_on_this_stack(name: &str, text: &str, base: u32) -> Result<Module, Diag> {
    match top(text, base, Want::Module)? {
        Parsed::Module(module) => Ok(Module { name: name.to_string(), ..module }),
        Parsed::Program(_) => unreachable!("要的是模块"),
    }
}

/// 不知道是程序还是模块：有 check（或探针）的是程序，只有函数的是模块。`name` 只有读出来是模块时用得上。
pub fn parse_any(name: &str, text: &str) -> Result<Parsed, Diag> {
    crate::stack::on_own_stack(|| {
        Ok(match top(text, 0, Want::Any)? {
            Parsed::Module(module) => Parsed::Module(Module { name: name.to_string(), ..module }),
            program => program,
        })
    })
}

#[derive(Clone, Copy, PartialEq)]
enum Want {
    Program,
    Module,
    Any,
}

fn top(text: &str, base: u32, want: Want) -> Result<Parsed, Diag> {
    let shift = |span: Span| Span { start: span.start.saturating_add(base), end: span.end.saturating_add(base) };
    if text.len() > MAX_SOURCE {
        return Err(Diag::new(shift(Span::new(0, 0)), format!("源文件有 {} 字节，超过了 {} KB 的上限", text.len(), MAX_SOURCE / 1024)));
    }
    // 记号的位置都挪到这个文件在数轴上的那一段；语法树里的位置全是从记号上来的。
    let mut toks = lex(text).map_err(|d| Diag { span: shift(d.span), via: d.via.map(shift), ..d })?;
    toks.iter_mut().for_each(|t| t.span = shift(t.span));
    let mut p = Parser { toks, i: 0, depth: 0, base };
    p.file(want)
}

struct Parser {
    toks: Vec<Token>,
    i: usize,
    depth: u32,
    /// 这个文件的开头在数轴上的哪里。
    base: u32,
}

type R<T> = Result<T, Diag>;

fn starts_upper(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_uppercase())
}

impl Parser {
    // ── 基础 ────────────────────────────────────────────────

    fn peek(&self) -> &Tok {
        &self.toks[self.i].tok
    }

    fn peek2(&self) -> &Tok {
        &self.toks[(self.i + 1).min(self.toks.len() - 1)].tok
    }

    fn span(&self) -> Span {
        self.toks[self.i].span
    }

    /// 上一个记号的结尾：报“这里少了什么”时指在这里，而不是指到下一行去。
    fn prev_end(&self) -> Span {
        if self.i == 0 {
            Span { start: self.base, end: self.base }
        } else {
            self.toks[self.i - 1].span.after()
        }
    }

    fn bump(&mut self) -> Token {
        let t = self.toks[self.i].clone();
        if self.i + 1 < self.toks.len() {
            self.i += 1;
        }
        t
    }

    fn at(&self, tok: &Tok) -> bool {
        self.peek() == tok
    }

    fn eat(&mut self, tok: &Tok) -> bool {
        let hit = self.at(tok);
        if hit {
            self.bump();
        }
        hit
    }

    /// “这里应该是 X，却是 Y”。保留字有各自的说法。
    fn unexpected(&self, want: &str) -> Diag {
        match self.peek() {
            Tok::Reserved(word) => reserved(word, self.span()),
            Tok::Eof => Diag::new(self.prev_end(), format!("文件到这里就结束了，还缺{want}")),
            // `&` 只有借缓冲区的时候写，两个地方：函数（和探针）的参数，调用的参数。
            Tok::Amp => Diag::new(self.span(), format!("这里应该是{want}，却是{}", self.got())).hint(format!("`&` 只用来借缓冲区，写在两个地方：{LENT_PARAM}。别的地方不写它：值都是直接传、直接拿")),
            _ => Diag::new(self.span(), format!("这里应该是{want}，却是{}", self.got())),
        }
    }

    /// 当前记号的叫法，前面带好空格，可以直接接在一句话后面。
    fn got(&self) -> String {
        let name = self.peek().describe();
        if name.starts_with('`') {
            format!(" {name}")
        } else {
            name
        }
    }

    /// 在该写名字的地方写了保留字。
    fn reserved_name(&self, word: &str) -> Diag {
        Diag::new(self.span(), format!("`{word}` 是保留字，不能当名字用")).hint(format!("这个词留给以后的版本。换一个名字，比如 {word}_"))
    }

    fn expect(&mut self, tok: Tok, want: &str) -> R<Span> {
        if self.at(&tok) {
            Ok(self.bump().span)
        } else {
            Err(self.unexpected(want))
        }
    }

    fn ident(&mut self, want: &str) -> R<Ident> {
        match self.peek() {
            Tok::Ident(_) => {
                let t = self.bump();
                let Tok::Ident(name) = t.tok else { unreachable!() };
                Ok(Ident { name, span: t.span })
            }
            Tok::Reserved(word) => Err(self.reserved_name(word)),
            _ => Err(self.unexpected(want)),
        }
    }

    fn enter(&mut self) -> R<()> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            return Err(Diag::new(self.span(), format!("这里太深了：嵌套和连写加起来超过了 {MAX_DEPTH} 层")).hint("把里面的部分拆出来，先用 let 起个名字"));
        }
        Ok(())
    }

    /// 一连串运算符或方法调用里又接了一个。
    fn chain(&mut self, links: &mut u32) -> R<()> {
        *links += 1;
        self.enter()
    }

    /// 逗号分隔的一串，直到 `close`（允许末尾多一个逗号）。`close` 本身也吃掉。
    fn list<T>(&mut self, close: Tok, close_name: &str, mut item: impl FnMut(&mut Self) -> R<T>) -> R<Vec<T>> {
        let mut out = Vec::new();
        loop {
            if self.eat(&close) {
                return Ok(out);
            }
            out.push(item(self)?);
            if !self.eat(&Tok::Comma) {
                self.expect(close.clone(), &format!(" `,` 或者{close_name}"))?;
                return Ok(out);
            }
        }
    }

    // ── 文件和 check ────────────────────────────────────────

    fn file(&mut self, want: Want) -> R<Parsed> {
        const NO_FUNCS: &str = "模块是只放函数和类型的文件：fn 名字(a: Str, n: Int) -> 类型 { … }，给别的文件用 use 引入";
        if self.at(&Tok::Eof) {
            return Err(match want {
                Want::Module => Diag::new(self.span(), "模块里没有函数").hint(NO_FUNCS),
                _ => Diag::new(self.span(), "文件里没有 check").hint("一个 .wye 文件写一项检查：check 名字() -> Finding … { … }"),
            });
        }
        let mut uses = Vec::new();
        while self.at_use() {
            uses.push(self.use_()?);
        }
        let (mut funcs, mut types) = (Vec::new(), Vec::new());
        self.items(&mut funcs, &mut types)?;
        if self.at(&Tok::Eof) {
            // 公理是程序外面的代码，得和用它的探针写在同一个文件里，让看这个文件的人一眼看全。
            if let Some(f) = funcs.iter().find(|f| f.axiom.is_some()) {
                return Err(Diag::new(f.name.span, "公理不能写在模块里").hint("公理是对程序外面的代码的假设，没有谁核对。它要和用它的探针写在同一个文件里：看这个文件的人要能一眼看全信了什么"));
            }
            return match want {
                _ if funcs.is_empty() && types.is_empty() && want != Want::Module => Err(Diag::new(self.prev_end(), "文件里没有 check").hint("use 只是把函数引进来。再写一项检查：check 名字() -> Finding … { … }")),
                _ if funcs.is_empty() && types.is_empty() => Err(Diag::new(self.prev_end(), "模块里没有函数").hint(NO_FUNCS)),
                Want::Program if funcs.is_empty() => Err(Diag::new(self.prev_end(), "文件里只有类型，没有 check").hint("类型是给检查用的：再写一项 check 名字() -> Finding … { … }，在里面用它们")),
                Want::Program => Err(Diag::new(self.prev_end(), "文件里只有函数，没有 check").hint("函数是给检查用的：再写一项 check 名字() -> Finding … { … }，在里面调用它们")),
                _ => Ok(Parsed::Module(Module { name: String::new(), uses, types, funcs })),
            };
        }
        // `probe` 不是保留字，只在文件的最外层有这个意思。
        let probe = matches!(self.peek(), Tok::Ident(word) if word == "probe");
        // `fix` 也一样。
        let fix = matches!(self.peek(), Tok::Ident(word) if word == "fix");
        if want == Want::Module {
            return Err(match self.peek() {
                _ if self.at_use() => self.late_use(),
                _ if probe || fix || self.at(&Tok::Check) => Diag::new(self.span(), format!("模块里只能有函数，这里却是一{}", if probe { "个探针" } else if fix { "项修复" } else { "项 check" })).hint("被别的文件 use 的文件是模块，只放函数（fn）和类型（struct、enum）。check 写在另一个文件里，把要用的函数 use 进去"),
                Tok::Reserved(word) => reserved(word, self.span()),
                _ => Diag::new(self.span(), format!("模块里只能有 use、fn、struct 和 enum，却是{}", self.got())).hint("检查一下花括号是不是多了一个 `}`"),
            });
        }
        if !probe && !fix && !self.at(&Tok::Check) {
            return Err(match self.peek() {
                _ if self.at_use() => self.late_use(),
                Tok::Reserved(word) => reserved(word, self.span()),
                _ => Diag::new(self.span(), format!("文件要以 check 或 fn 开头，却是{}", self.got())).hint("一个文件里只有一项 check，加上它用到的函数（fn）和类型（struct、enum），不能有别的定义"),
            });
        }
        let check = if probe {
            self.probe()?
        } else if fix {
            self.fix()?
        } else {
            self.check()?
        };
        self.items(&mut funcs, &mut types)?;
        // 公理只给探针用：检查和修复是下发到节点上执行的，节点上没有外面的代码。
        if let Some(f) = funcs.iter().find(|f| f.axiom.is_some() && !probe) {
            return Err(Diag::new(f.name.span, format!("公理只能给探针用，这个文件里是一项{}", if fix { "修复" } else { "检查" })).hint("检查和修复是发到节点上执行的，节点只有标准库，没有外面的代码。探针是编进别的程序里的，只有它用得上公理"));
        }
        match self.peek() {
            Tok::Eof => Ok(Parsed::Program(File { uses, types, funcs, check })),
            Tok::Check if !probe && !fix => Err(Diag::new(self.span(), "一个文件只能有一项 check").hint("一件工具只做一项检查；另一项放到另一个文件里")),
            _ if self.at_use() => Err(self.late_use()),
            Tok::Reserved(word) => Err(reserved(word, self.span())),
            _ if probe => Err(Diag::new(self.span(), format!("probe 已经在上面结束了，后面却还有{}", self.got())).hint("一个文件只写一个探针；也检查一下花括号是不是多了一个 `}`")),
            _ if fix => Err(Diag::new(self.span(), format!("fix 已经在上面结束了，后面却还有{}", self.got())).hint("一个文件只写一项修复，检查写在另一个文件里；也检查一下花括号是不是多了一个 `}`")),
            _ => Err(Diag::new(self.span(), format!("check 已经在上面结束了，后面却还有{}", self.got())).hint("检查一下花括号是不是多了一个 `}`")),
        }
    }

    fn check(&mut self) -> R<Check> {
        let start = self.expect(Tok::Check, " `check`")?;
        let name = self.ident("这项检查的名字")?;
        if starts_upper(&name.name) {
            return Err(Diag::new(name.span, format!("检查的名字 `{}` 要用小写字母开头", name.name)).hint("大写开头留给类型和变体"));
        }
        self.no_generics("check")?;
        self.expect(Tok::LParen, " `(`")?;
        if !self.at(&Tok::RParen) {
            return Err(Diag::new(self.span(), "阶段一的 check 不带参数").hint("写成 check 名字() -> Finding；要用的路径、端口直接写在程序里"));
        }
        self.bump();
        if !self.at(&Tok::Arrow) {
            return Err(Diag::new(self.prev_end(), "check 要写明返回类型").hint("写成 check 名字() -> Finding"));
        }
        self.bump();
        let ret = self.ty()?;
        let contract = self.contract(false)?;
        let body = self.block()?;
        Ok(Check { probe: false, fix: false, params: Vec::new(), span: start.to(body.span), name, ret, contract, body })
    }

    /// `fix 名字() -> Outcome 契约 { … }`
    fn fix(&mut self) -> R<Check> {
        const SHAPE: &str = "写成 fix 名字() -> Outcome tightens \"/路径\" budget steps N total { … }";
        let start = self.bump().span;
        let name = self.ident("这项修复的名字")?;
        if starts_upper(&name.name) {
            return Err(Diag::new(name.span, format!("修复的名字 `{}` 要用小写字母开头", name.name)).hint("大写开头留给类型和变体"));
        }
        self.no_generics("fix")?;
        self.expect(Tok::LParen, " `(`")?;
        if !self.at(&Tok::RParen) {
            return Err(Diag::new(self.span(), "fix 不带参数").hint(format!("要改的路径直接写在程序里。{SHAPE}")));
        }
        self.bump();
        if !self.at(&Tok::Arrow) {
            return Err(Diag::new(self.prev_end(), "fix 要写明返回类型").hint(SHAPE));
        }
        self.bump();
        let ret = self.ty()?;
        let contract = self.contract(true)?;
        let body = self.block()?;
        Ok(Check { probe: false, fix: true, params: Vec::new(), span: start.to(body.span), name, ret, contract, body })
    }

    /// 检查、修复、探针的名字后面不能跟 `<T>`。
    fn no_generics(&self, what: &str) -> R<()> {
        if self.at(&Tok::Lt) {
            return Err(Diag::new(self.span(), format!("{what} 不带类型参数")).hint("只有函数（fn）能带类型参数：fn 名字<T>(x: T) -> T { … }。去掉这里的 `<…>`"));
        }
        Ok(())
    }

    /// 最外层的一个函数：`fn …`，或者一条公理 `axiom fn …;`。
    fn at_fn(&self) -> bool {
        matches!(self.peek(), Tok::Reserved("fn" | "axiom"))
    }

    /// 最外层的一个类型：`struct …` 或者 `enum …`。
    fn at_type(&self) -> bool {
        matches!(self.peek(), Tok::Reserved("struct" | "enum"))
    }

    /// 最外层的函数和类型，一个接一个，先写哪个都行。
    fn items(&mut self, funcs: &mut Vec<FnDef>, types: &mut Vec<TypeDef>) -> R<()> {
        loop {
            if self.at_fn() {
                funcs.push(self.func()?);
            } else if self.at_type() {
                types.push(self.type_def()?);
            } else {
                return Ok(());
            }
        }
    }

    /// 自己定义的类型的名字：大写开头，不止一个字母（一个大写字母是类型参数）。
    fn type_name(&self, name: &Ident) -> R<()> {
        if !starts_upper(&name.name) {
            return Err(Diag::new(name.span, format!("类型的名字 `{}` 要用大写字母开头", name.name)).hint("小写开头的是变量和函数。比如 Token、LexError"));
        }
        if name.name.len() == 1 {
            return Err(Diag::new(name.span, format!("类型的名字 `{}` 只有一个字母", name.name)).hint("一个大写字母是留给类型参数的（fn 名字<T>(…)）。起一个长一点的名字，比如 Token"));
        }
        Ok(())
    }

    /// `struct 名字 { 成员: 类型, … }` 或者 `enum 名字 { 变体, 变体(类型, …) }`。
    /// `struct`、`enum` 只在文件的最外层有这个意思，别处还是保留字。
    fn type_def(&mut self) -> R<TypeDef> {
        const STRUCT: &str = "写成 struct 名字 { 成员: 类型, 成员: 类型 }";
        const ENUM: &str = "写成 enum 名字 { 变体, 变体(类型, 类型) }";
        let word = self.bump();
        let record = word.tok == Tok::Reserved("struct");
        let shape = if record { STRUCT } else { ENUM };
        let name = self.ident("类型的名字")?;
        self.type_name(&name)?;
        if self.at(&Tok::Lt) {
            return Err(Diag::new(self.span(), "自己定义的类型不带类型参数").hint("去掉 `<…>`，成员是什么类型就直接写什么类型。只有函数能带类型参数"));
        }
        if record && self.at(&Tok::LParen) {
            return Err(Diag::new(self.span(), "struct 的成员要有名字").hint(STRUCT));
        }
        if !self.at(&Tok::LBrace) {
            return Err(Diag::new(self.prev_end(), format!("`{}` 后面少了花括号里的定义", name.name)).hint(shape));
        }
        let open = self.bump().span;
        let kind = if record {
            let fields = self.list(Tok::RBrace, " `}`", |p| {
                let name = p.ident("成员的名字")?;
                if starts_upper(&name.name) {
                    return Err(Diag::new(name.span, format!("成员的名字 `{}` 要用小写字母开头", name.name)).hint(STRUCT));
                }
                if !p.at(&Tok::Colon) {
                    return Err(Diag::new(p.prev_end(), format!("成员 `{}` 后面少了 `: 类型`", name.name)).hint(STRUCT));
                }
                p.bump();
                Ok(FieldDef { name, ty: p.ty()? })
            })?;
            if fields.is_empty() {
                return Err(Diag::new(open.to(self.prev_end()), "struct 里一个成员都没有").hint(STRUCT));
            }
            TypeDefKind::Struct(fields)
        } else {
            let variants = self.list(Tok::RBrace, " `}`", |p| {
                let name = p.ident("变体的名字")?;
                if !starts_upper(&name.name) {
                    return Err(Diag::new(name.span, format!("变体的名字 `{}` 要用大写字母开头", name.name)).hint(ENUM));
                }
                match p.peek() {
                    Tok::LBrace => return Err(Diag::new(p.span(), "变体带的值没有名字").hint(format!("按位置写在括号里：{}(类型, 类型)。要有名字的话，另外定义一个 struct，把它放进来", name.name))),
                    Tok::Eq => return Err(Diag::new(p.span(), "变体不能指定数值").hint("去掉 `= …`。变体只有名字，不对应数字")),
                    _ => {}
                }
                let fields = if p.at(&Tok::LParen) {
                    let open = p.bump().span;
                    let fields = p.list(Tok::RParen, " `)`", Self::ty)?;
                    if fields.is_empty() {
                        return Err(Diag::new(open.to(p.prev_end()), "括号里没有写带的是什么类型的值").hint("不带值的变体不写括号"));
                    }
                    fields
                } else {
                    Vec::new()
                };
                Ok(VariantDef { name, fields })
            })?;
            if variants.is_empty() {
                return Err(Diag::new(open.to(self.prev_end()), "enum 里一种情况都没有").hint(ENUM));
            }
            TypeDefKind::Enum(variants)
        };
        if self.at(&Tok::Semi) {
            return Err(Diag::new(self.span(), "类型的定义后面不写分号").hint("去掉这个 `;`"));
        }
        Ok(TypeDef { span: word.span.to(self.prev_end()), name, kind })
    }

    fn at_use(&self) -> bool {
        matches!(self.peek(), Tok::Reserved("use"))
    }

    fn late_use(&self) -> Diag {
        Diag::new(self.span(), "use 要写在文件的最前面").hint("把它挪到第一个 fn、struct、enum 和 check 的前面：读程序的人先看到用了别的文件里的哪些函数")
    }

    /// `use 模块名::{函数名, 类型名};` 或者 `use 模块名::函数名;`。大写开头的是类型。`use` 只在文件的最前面有这个意思，别处还是保留字。
    fn use_(&mut self) -> R<Use> {
        const SHAPE: &str = "写成 use 模块名::{函数名, 函数名};";
        let start = self.bump().span;
        let module = self.ident("模块的名字")?;
        if module.name.contains(|c: char| c.is_ascii_uppercase()) {
            // 有的文件系统不分大小写：不限制的话，同一个程序在一台机器上找得到模块，换一台就找不到。
            return Err(Diag::new(module.span, format!("模块的名字 `{}` 里不能有大写字母", module.name)).hint("模块名就是文件名去掉 .wye，只用小写字母、数字和下划线：text.wye 是模块 text"));
        }
        if matches!(self.peek(), Tok::Slash | Tok::Dot | Tok::DotDot | Tok::Minus) {
            return Err(Diag::new(self.span(), "模块的名字是一个词，不是路径").hint("模块只能是同一个目录下的文件，名字是文件名去掉 .wye：只用小写字母、数字和下划线"));
        }
        if !self.at(&Tok::ColonColon) {
            return Err(Diag::new(self.prev_end(), format!("没有写要从 `{}` 引入哪个函数", module.name)).hint(SHAPE));
        }
        self.bump();
        let names = match self.peek() {
            Tok::LBrace => {
                let open = self.bump().span;
                let names = self.list(Tok::RBrace, " `}`", Self::use_name)?;
                if names.is_empty() {
                    return Err(Diag::new(open.to(self.prev_end()), "花括号里没有写引入哪个函数").hint(SHAPE));
                }
                names
            }
            Tok::Star => return Err(Diag::new(self.span(), "不能用 `*` 把整个模块引进来").hint("用到哪个函数就写哪个：use text::{field, key_value}; 读程序的人要能一眼看出每个函数是从哪里来的")),
            _ => vec![self.use_name()?],
        };
        if self.at(&Tok::ColonColon) {
            return Err(Diag::new(self.span(), "模块不分层").hint("只有 模块名::函数名 这一层。模块就是同一个目录下的一个文件"));
        }
        if !self.at(&Tok::Semi) {
            return Err(Diag::new(self.prev_end(), "use 这一句后面少了分号 `;`").hint(SHAPE));
        }
        let end = self.bump().span;
        Ok(Use { span: start.to(end), module, names })
    }

    fn use_name(&mut self) -> R<Ident> {
        let name = self.ident("要引入的函数或者类型的名字")?;
        // 大写开头的是那个模块里定义的类型。一个大写字母是类型参数，哪个模块里都没有这样的类型。
        if starts_upper(&name.name) && name.name.len() == 1 {
            return Err(Diag::new(name.span, format!("引入不了 `{}`：一个大写字母是类型参数的名字", name.name)).hint("能引入的是模块里定义的函数（小写开头）和类型（大写开头、不止一个字母）"));
        }
        if matches!(self.peek(), Tok::Reserved("as")) {
            return Err(Diag::new(self.span(), if starts_upper(&name.name) { "引入的类型不能改名" } else { "引入的函数不能改名" }).hint("去掉 as 和后面的名字。两个模块里有同名的函数时，只能引入其中一个"));
        }
        Ok(name)
    }

    /// `fn 名字(a: Str, n: Int) -> 类型 { … }`。`fn` 只在文件的最外层有这个意思，别处还是保留字。
    /// 返回类型后面可以接 `requires 条件`、`ensures 条件`，各最多一次，`requires` 在前。
    /// 会调用自己的函数再接两样，两样都要写：`decreases 参数名`、`calls N else 值`，照这个先后。
    fn func(&mut self) -> R<FnDef> {
        const RECUR: &str = "会调用自己的函数要写明两样，写在 requires、ensures 的后面、花括号的前面：decreases depth（哪个参数每调用一层都变小）和 calls 4096 else None（从外面调用一次，函数体最多走几遍；走完了再调用，交出的就是 else 后面那个写死的值）";
        const SHAPE: &str = "写成 fn 名字(a: Str, n: Int) -> 类型 { … }";
        const ORDER: &str = "写成 fn 名字(…) -> 类型 requires 条件 ensures 条件 { … }：先说要求什么，再说保证什么";
        const AXIOM: &str = "写成 axiom fn 名字(text: Str max 64) -> Int ensures result >= 0 budget steps 200;  公理是程序外面的代码：这里写它收什么、交什么、保证什么、调用一次记多少步，没有函数体";
        let mut start = self.bump().span;
        // `axiom` 只在文件的最外层、紧跟着 `fn` 才有这个意思，别处还是保留字。
        let is_axiom = !matches!(self.toks[self.i - 1].tok, Tok::Reserved("fn"));
        if is_axiom {
            if !matches!(self.peek(), Tok::Reserved("fn")) {
                return Err(Diag::new(self.span(), format!("axiom 后面要跟着 fn，这里却是{}", self.got())).hint(AXIOM));
            }
            start = start.to(self.bump().span);
        }
        let mut cost: Option<Axiom> = None;
        let name = self.ident(if is_axiom { "这条公理的名字" } else { "这个函数的名字" })?;
        if starts_upper(&name.name) {
            return Err(Diag::new(name.span, format!("函数的名字 `{}` 要用小写字母开头", name.name)).hint("大写开头留给类型和变体"));
        }
        if is_axiom && self.at(&Tok::Lt) {
            return Err(Diag::new(self.span(), "公理不带类型参数").hint("公理说的是程序外面一个确定的函数：它收的、交的是哪种数据都要写明。去掉这里的 `<…>`"));
        }
        let generics = if self.at(&Tok::Lt) { self.generics()? } else { Vec::new() };
        self.expect(Tok::LParen, " `(`")?;
        let params = self.list(Tok::RParen, " `)`", Self::fn_param)?;
        if !self.at(&Tok::Arrow) {
            return Err(Diag::new(self.prev_end(), "函数要写明返回类型").hint(SHAPE));
        }
        self.bump();
        let ret = self.ty()?;
        // `-> Str max 64`：公理交出来的文字最长多少。函数不写这个：它交出来的文字多长，核对的时候从函数体算得出来。
        let mut ret_max = None;
        if matches!(self.peek(), Tok::Ident(word) if word == "max") {
            const SHAPE: &str = "写成 axiom fn 名字(text: Str max 4K) -> Str max 64 budget steps 200;  交出来的每一段文字最长 64 字节";
            if !is_axiom {
                return Err(Diag::new(self.span(), "函数的返回类型后面不写 max").hint("函数交出来的文字最长多少，核对的时候从函数体算得出来，不用写。只有公理（函数体在程序外面）要写"));
            }
            self.bump();
            let span = self.span();
            let Tok::Int(value) = *self.peek() else { return Err(self.unexpected(" max 后面的上限，一个整数").hint(SHAPE)) };
            self.bump();
            if value == 0 || value > MAX_INPUT {
                return Err(Diag::new(span, format!("公理交出来的文字的上限要在 1 字节到 {}M 之间", MAX_INPUT >> 20)).hint(SHAPE));
            }
            ret_max = Some(Max { value, span });
        }
        let (mut requires, mut ensures) = (None, None);
        let (mut decreases, mut calls): (Option<Ident>, Option<Calls>) = (None, None);
        loop {
            let at = self.span();
            match self.peek() {
                Tok::Reserved(word @ ("requires" | "ensures")) if cost.is_some() => return Err(Diag::new(at, format!("{word} 要写在 budget 的前面")).hint(AXIOM)),
                Tok::Reserved(word @ ("requires" | "ensures")) if decreases.is_some() || calls.is_some() => return Err(Diag::new(at, format!("{word} 要写在 decreases 和 calls 的前面")).hint(RECUR)),
                Tok::Reserved("decreases") if is_axiom => return Err(Diag::new(at, "公理上不写 decreases").hint("公理的函数体在程序外面，它里面怎么调用，这里看不到也核对不了。公理只写参数上的 max、requires、ensures 和 budget steps")),
                Tok::Ident(word) if is_axiom && word == "calls" => return Err(Diag::new(at, "公理上不写 calls").hint("公理的函数体在程序外面，它里面怎么调用，这里看不到也核对不了。公理只写参数上的 max、requires、ensures 和 budget steps")),
                Tok::Reserved("decreases") if decreases.is_some() => return Err(Diag::new(at, "decreases 写了两次").hint("只有一个参数能当深度：每一处调用自己，都要把它减小")),
                Tok::Reserved("decreases") if calls.is_some() => return Err(Diag::new(at, "decreases 要写在 calls 的前面").hint(RECUR)),
                Tok::Reserved("decreases") => {
                    self.bump();
                    if !matches!(self.peek(), Tok::Ident(_)) {
                        return Err(self.unexpected(" decreases 后面的参数名").hint(RECUR));
                    }
                    decreases = Some(self.ident("参数的名字")?);
                }
                Tok::Ident(word) if word == "calls" => {
                    if calls.is_some() {
                        return Err(Diag::new(at, "calls 写了两次").hint(RECUR));
                    }
                    self.bump();
                    let Tok::Int(value) = *self.peek() else { return Err(self.unexpected(" calls 后面的次数，一个整数").hint(RECUR)) };
                    let span = at.to(self.bump().span);
                    if value == 0 || value > MAX_RECUR_CALLS {
                        return Err(Diag::new(span, format!("calls 后面的次数要在 1 到 {MAX_RECUR_CALLS} 之间")).hint("这个数是从外面调用一次、函数体最多走几遍。最坏的步数就是函数体走一遍的步数乘上它，所以够用就行，不要往大里写"));
                    }
                    if !self.at(&Tok::Else) {
                        return Err(Diag::new(self.prev_end(), "calls 后面少了 else 和一个值").hint(format!("次数用完以后再调用，函数体不走了，交出的就是这个值。比如 calls {value} else None、calls {value} else Err(ParseError::TooLong)、calls {value} else -1")));
                    }
                    self.bump();
                    if self.at(&Tok::LBrace) {
                        return Err(Diag::new(self.span(), "else 后面没有写值").hint(format!("写一个写死的值，类型是这个函数的返回类型。比如 calls {value} else None")));
                    }
                    calls = Some(Calls { value, span, otherwise: self.expr()? });
                }
                Tok::Reserved("requires") if ensures.is_some() => return Err(Diag::new(at, "requires 要写在 ensures 的前面").hint(ORDER)),
                Tok::Reserved("requires") if requires.is_some() => return Err(Diag::new(at, "requires 写了两次").hint("合成一条，用 && 连起来：requires n >= 0 && n <= 64")),
                Tok::Reserved("ensures") if ensures.is_some() => return Err(Diag::new(at, "ensures 写了两次").hint("合成一条，用 && 连起来：ensures result >= 0 && result <= 64")),
                Tok::Reserved("requires") => requires = Some(self.condition("requires", "requires n >= 0 && n <= 64")?),
                Tok::Reserved("ensures") => ensures = Some(self.condition("ensures", "ensures result >= 0 && result <= 64")?),
                Tok::Ident(word) if is_axiom && word == "budget" => {
                    if cost.is_some() {
                        return Err(Diag::new(at, "budget 写了两次").hint(AXIOM));
                    }
                    self.bump();
                    let item = self.budget_item()?;
                    if item.kind != BudgetKind::Steps {
                        return Err(Diag::new(item.span, "公理的预算只有步数").hint(AXIOM));
                    }
                    if self.at(&Tok::Comma) {
                        return Err(Diag::new(self.span(), "公理的预算只有步数").hint(AXIOM));
                    }
                    cost = Some(Axiom { steps: item.value, span: item.span });
                }
                Tok::Ident(word) if is_axiom && matches!(word.as_str(), "reads" | "stats" | "sees" | "total" | "tightens" | "demotes") => {
                    return Err(Diag::new(at, format!("公理上不写 `{word}`")).hint("外面的代码碰什么、会不会停，这里核对不了，写了也没有人查。公理只写参数上的 max、requires、ensures 和 budget steps"));
                }
                Tok::Ident(word) if matches!(word.as_str(), "reads" | "stats" | "sees" | "budget" | "total") => {
                    return Err(Diag::new(at, format!("函数上不写 `{word}`")).hint("函数碰不了系统，reads、budget、total 这些只写在 check 上。函数自己的契约是参数上的 max，加上 requires 和 ensures"));
                }
                _ => break,
            }
        }
        if is_axiom {
            if cost.is_none() {
                return Err(Diag::new(self.prev_end(), "公理没有写调用一次记多少步").hint(format!("在最后加上 budget steps N。这个数是信着的：算整个探针最坏多少步的时候，每调用它一次就记这么多。{AXIOM}")));
            }
            if self.at(&Tok::LBrace) {
                return Err(Diag::new(self.span(), "公理没有函数体").hint("公理是程序外面的代码，这里只有它的契约，用分号结束。要自己写函数体的话，去掉 axiom 和 budget"));
            }
            if !self.at(&Tok::Semi) {
                return Err(Diag::new(self.prev_end(), "公理这一句后面少了分号 `;`").hint(AXIOM));
            }
            let end = self.bump().span;
            return Ok(FnDef { span: start.to(end), name, generics, params, ret, ret_max, requires, ensures, axiom: cost, decreases: None, calls: None, body: Block { stmts: Vec::new(), tail: None, span: end } });
        }
        // 两样要一起写：只写一样，另一样是什么没有默认的说法。
        match (&decreases, &calls) {
            (Some(name), None) => return Err(Diag::new(name.span, "写了 decreases，却没有写 calls").hint(RECUR)),
            (None, Some(c)) => return Err(Diag::new(c.span, "写了 calls，却没有写 decreases").hint(RECUR)),
            _ => {}
        }
        let body = self.block()?;
        Ok(FnDef { span: start.to(body.span), name, generics, params, ret, ret_max, requires, ensures, axiom: None, decreases, calls, body })
    }

    /// 函数名后面的 `<T, U: Eq>`：类型参数。每个是一个大写字母；后面可以带一个约束，只有 `Eq` 这一种。
    fn generics(&mut self) -> R<Vec<Generic>> {
        const SHAPE: &str = "写成 fn 名字<T>(x: Option<T>, fallback: T) -> T { … }：T 代表某一种数据，调用的地方是哪一种就是哪一种";
        const BOUND: &str = "Wye 里没有 trait，约束只有 Eq 一种：写成 <T: Eq>，这种值在函数里就可以用 == 和 != 比，调用的地方给的得是 Int、Str 或 Bool。比大小、运算、调用方法，类型参数的值都做不了";
        let open = self.bump().span;
        let mut out: Vec<Generic> = Vec::new();
        loop {
            if self.at(&Tok::Gt) {
                break;
            }
            let name = self.ident("类型参数的名字，一个大写字母")?;
            if name.name.len() != 1 || !starts_upper(&name.name) {
                return Err(Diag::new(name.span, format!("类型参数的名字要是一个大写字母，这里是 `{}`", name.name)).hint("写成 T、U、A、B 这样。一个字母就够了：它只在这一个函数里有意思"));
            }
            if out.iter().any(|g| g.name.name == name.name) {
                return Err(Diag::new(name.span, format!("类型参数 `{}` 写了两次", name.name)).hint("两个不同的类型参数用两个字母：<T, U>"));
            }
            if out.len() == MAX_TPARAMS {
                return Err(Diag::new(name.span, format!("一个函数最多 {MAX_TPARAMS} 个类型参数")));
            }
            let mut eq = None;
            if self.at(&Tok::Colon) {
                self.bump();
                if !matches!(self.peek(), Tok::Ident(_)) {
                    return Err(Diag::new(self.span(), format!("冒号后面要写约束的名字 Eq，这里却是{}", self.got())).hint(BOUND));
                }
                let bound = self.ident("约束的名字 Eq")?;
                if bound.name != "Eq" {
                    return Err(Diag::new(bound.span, format!("类型参数的约束只有 Eq 一种，这里是 `{}`", bound.name)).hint(BOUND));
                }
                if self.at(&Tok::Plus) {
                    return Err(Diag::new(self.span(), "一个类型参数只写一个约束").hint(BOUND));
                }
                eq = Some(bound.span);
            }
            out.push(Generic { name, eq });
            match self.peek() {
                Tok::Comma => {
                    self.bump();
                }
                Tok::Gt => break,
                Tok::Eq => return Err(Diag::new(self.span(), "类型参数没有默认值").hint("去掉 `=` 和后面的类型：它是哪一种，由调用的地方给的参数决定")),
                _ => return Err(self.unexpected(" `,` 或 `>`").hint(SHAPE)),
            }
        }
        let close = self.bump().span;
        if out.is_empty() {
            return Err(Diag::new(open.to(close), "尖括号里没有写类型参数").hint(format!("不是泛型函数就去掉 `<>`。{SHAPE}")));
        }
        Ok(out)
    }

    /// `requires`、`ensures` 后面的条件。这里只管读成一个表达式；能写什么由类型那一层说。
    fn condition(&mut self, word: &str, example: &str) -> R<Expr> {
        self.bump();
        if self.at(&Tok::LBrace) {
            return Err(Diag::new(self.span(), format!("{word} 后面没有写条件")).hint(format!("比如 {example}；没有要写的就把 {word} 去掉")));
        }
        self.expr()
    }

    fn fn_param(&mut self) -> R<FnParam> {
        if self.at(&Tok::Mut) {
            return Err(Diag::new(self.span(), "函数的参数不能改").hint("去掉 mut。要改的话在函数里另起一个变量：let mut n = 参数;"));
        }
        let name = self.ident("参数的名字")?;
        if starts_upper(&name.name) {
            return Err(Diag::new(name.span, format!("参数的名字 `{}` 要用小写字母开头", name.name)).hint("大写开头留给类型和变体"));
        }
        if !self.at(&Tok::Colon) {
            return Err(Diag::new(self.prev_end(), format!("参数 `{}` 没有写类型", name.name)).hint("参数写成 名字: 类型，比如 line: Str"));
        }
        self.bump();
        // `xs: &mut [T; max N]`：借来的缓冲区。
        let mut lent = None;
        if self.at(&Tok::Amp) {
            lent = Some(self.lend_mark(LENT_PARAM)?);
            if !self.at(&Tok::LBracket) {
                return Err(Diag::new(self.span(), "&mut 后面只能是缓冲区的类型").hint(LENT_PARAM));
            }
        }
        let ty = self.ty()?;
        let mut max = None;
        if matches!(self.peek(), Tok::Ident(word) if word == "max") {
            const SHAPE: &str = "写成 line: Str max 4K：这个参数里的文字最长多少字节";
            self.bump();
            let span = self.span();
            let Tok::Int(value) = *self.peek() else { return Err(self.unexpected(" max 后面的上限，一个整数").hint(SHAPE)) };
            self.bump();
            if value == 0 || value > MAX_INPUT {
                return Err(Diag::new(span, format!("参数的上限要在 1 字节到 {}M 之间", MAX_INPUT >> 20)).hint(SHAPE));
            }
            max = Some(Max { value, span });
        }
        Ok(FnParam { name, lent, ty, max })
    }

    /// `&mut`：两个词，少了后面那个就说清楚。
    fn lend_mark(&mut self, shape: &str) -> R<Span> {
        let start = self.bump().span;
        if !self.at(&Tok::Mut) {
            return Err(Diag::new(start, "`&` 后面要跟着 mut").hint(format!("Wye 里没有别的引用：文字、数、自己定义的类型都直接传值。能借的只有缓冲区。{shape}")));
        }
        Ok(start.to(self.bump().span))
    }

    /// `probe 名字(参数: Str max 8K) -> 类型 契约 { … }`
    fn probe(&mut self) -> R<Check> {
        const SHAPE: &str = "写成 probe 名字(line: Str max 8K) -> 类型 budget steps N total { … }";
        let start = self.bump().span;
        let name = self.ident("这个探针的名字")?;
        if starts_upper(&name.name) {
            return Err(Diag::new(name.span, format!("探针的名字 `{}` 要用小写字母开头", name.name)).hint("大写开头留给类型和变体"));
        }
        self.no_generics("probe")?;
        let open = self.expect(Tok::LParen, " `(`")?;
        let params = self.list(Tok::RParen, " `)`", Self::param)?;
        if params.is_empty() {
            return Err(Diag::new(open.to(self.prev_end()), "探针至少要有一个参数").hint(SHAPE));
        }
        if !self.at(&Tok::Arrow) {
            return Err(Diag::new(self.prev_end(), "probe 要写明返回类型").hint(SHAPE));
        }
        self.bump();
        let ret = self.ty()?;
        let contract = self.contract(false)?;
        let body = self.block()?;
        Ok(Check { probe: true, fix: false, params, span: start.to(body.span), name, ret, contract, body })
    }

    fn param(&mut self) -> R<Param> {
        const SHAPE: &str = "参数写成 line: Str max 8K：最长多少字节是契约的一部分，更长的输入不会交给探针";
        let name = self.ident("参数的名字")?;
        if starts_upper(&name.name) {
            return Err(Diag::new(name.span, format!("参数的名字 `{}` 要用小写字母开头", name.name)).hint(SHAPE));
        }
        self.expect(Tok::Colon, " `:`")?;
        if self.at(&Tok::Amp) {
            let mark = self.lend_mark(OUT_PARAM)?;
            if !self.at(&Tok::LBracket) {
                return Err(Diag::new(self.span(), "&mut 后面只能是缓冲区的类型").hint(OUT_PARAM));
            }
            let ty = self.ty()?;
            if matches!(self.peek(), Tok::Ident(word) if word == "max") {
                return Err(Diag::new(self.span(), "缓冲区后面不写 max").hint("最多几个成员写在方括号里：out: &mut [Byte; max 1M]"));
            }
            return Ok(Param { name, max: 0, out: Some((mark, ty)) });
        }
        let ty = self.ty()?;
        if !matches!(&ty.kind, TypeKind::Named { name, args } if name.name == "Str" && args.is_empty()) {
            let hint = if matches!(ty.kind, TypeKind::Array { .. }) { OUT_PARAM } else { SHAPE };
            return Err(Diag::new(ty.span, "探针的参数只能是 Str").hint(hint));
        }
        if !matches!(self.peek(), Tok::Ident(word) if word == "max") {
            return Err(Diag::new(self.prev_end(), "这个参数没有写最长多少字节").hint(SHAPE));
        }
        self.bump();
        let at = self.span();
        let Tok::Int(max) = *self.peek() else { return Err(self.unexpected(" max 后面的上限，一个整数")) };
        self.bump();
        if max == 0 || max > MAX_INPUT {
            return Err(Diag::new(at, format!("参数的上限要在 1 字节到 {}M 之间", MAX_INPUT >> 20)).hint(SHAPE));
        }
        Ok(Param { name, max, out: None })
    }

    // ── 契约 ────────────────────────────────────────────────

    /// `fix`：这是修复的契约，可以写 `tightens`、`demotes`。
    fn contract(&mut self, fix: bool) -> R<Vec<Clause>> {
        let words = if fix { FIX_WORDS } else { CONTRACT_WORDS };
        let mut out: Vec<Clause> = Vec::new();
        loop {
            let start = self.span();
            let word = match self.peek() {
                Tok::LBrace => return Ok(out),
                Tok::Ident(word) => word.clone(),
                Tok::Reserved(word @ ("requires" | "ensures")) => {
                    let kind = if fix { "fix" } else { "check" };
                    return Err(Diag::new(start, format!("{kind} 的契约里没有 `{word}`")).hint(format!("requires、ensures 是写在函数（fn）上的：对参数的要求、对交出来的值的保证。{kind} 没有参数，它的契约只有 {words}")));
                }
                _ => return Err(self.unexpected(&format!("契约（{words}）或者程序体的 `{{`"))),
            };
            let kind = match word.as_str() {
                "tightens" | "demotes" if !fix => {
                    return Err(Diag::new(start, format!("只有修复能声明 `{word}`")).hint(format!("检查是只读的，探针什么都不碰。要改东西，另写一项修复：fix 名字() -> Outcome {word} \"/路径\" budget steps N total {{ … }}")));
                }
                "reads" | "stats" | "tightens" | "demotes" => {
                    self.bump();
                    let mut paths: Vec<StrLit> = Vec::new();
                    loop {
                        let path = self.path_lit(&word)?;
                        let earlier = out.iter().filter_map(|c| match &c.kind {
                            ClauseKind::Reads(ps) if word == "reads" => Some(ps),
                            ClauseKind::Stats(ps) if word == "stats" => Some(ps),
                            ClauseKind::Tightens(ps) if word == "tightens" => Some(ps),
                            ClauseKind::Demotes(ps) if word == "demotes" => Some(ps),
                            _ => None,
                        });
                        if earlier.flatten().chain(&paths).any(|p| p.value == path.value) {
                            return Err(Diag::new(path.span, format!("{word} 里 \"{}\" 写了两次", path.value)).hint("同一个路径只写一次"));
                        }
                        paths.push(path);
                        if !self.eat(&Tok::Comma) {
                            break;
                        }
                    }
                    match word.as_str() {
                        "reads" => ClauseKind::Reads(paths),
                        "stats" => ClauseKind::Stats(paths),
                        "tightens" => ClauseKind::Tightens(paths),
                        _ => ClauseKind::Demotes(paths),
                    }
                }
                "sees" => {
                    self.bump();
                    let mut facts: Vec<Ident> = Vec::new();
                    loop {
                        let fact = self.fact()?;
                        let earlier = out.iter().filter_map(|c| match &c.kind {
                            ClauseKind::Sees(fs) => Some(fs),
                            _ => None,
                        });
                        if earlier.flatten().chain(&facts).any(|f| f.name == fact.name) {
                            return Err(Diag::new(fact.span, format!("sees 里 `{}` 写了两次", fact.name)).hint("同一种事实来源只写一次"));
                        }
                        facts.push(fact);
                        if !self.eat(&Tok::Comma) {
                            break;
                        }
                    }
                    ClauseKind::Sees(facts)
                }
                "budget" => {
                    self.bump();
                    if out.iter().any(|c| matches!(c.kind, ClauseKind::Budget(_))) {
                        return Err(Diag::new(start, "budget 写了两次").hint("合成一行：budget steps 20_000, bytes 256K"));
                    }
                    let mut items: Vec<BudgetItem> = Vec::new();
                    loop {
                        let item = self.budget_item()?;
                        if items.iter().any(|i| i.kind == item.kind) {
                            return Err(Diag::new(item.span, "同一项预算写了两次"));
                        }
                        items.push(item);
                        if !self.eat(&Tok::Comma) {
                            break;
                        }
                    }
                    ClauseKind::Budget(items)
                }
                "total" => {
                    self.bump();
                    if out.iter().any(|c| c.kind == ClauseKind::Total) {
                        return Err(Diag::new(start, "total 写了两次"));
                    }
                    ClauseKind::Total
                }
                "writes" | "deletes" | "net" | "connects" | "sends" | "exec" | "execs" | "runs" | "spawns" if fix => {
                    return Err(Diag::new(start, format!("修复不能声明 `{word}`")).hint("修复能做的动作只有两种：tightens \"/路径\"（去掉这个文件的“其他用户可写”）、demotes \"/路径\"（去掉这个文件的 SUID、SGID 位）。不能写内容、不能删东西、不能联网、不能执行命令"));
                }
                "writes" | "deletes" | "net" | "connects" | "sends" | "exec" | "execs" | "runs" | "spawns" => {
                    return Err(Diag::new(start, format!("阶段一的检查不能声明 `{word}`")).hint("检查是只读的：不能写文件、不能联网、不能执行命令。契约只有 reads、stats、sees、budget、total"));
                }
                _ => return Err(Diag::new(start, format!("不认识的契约 `{word}`")).hint(format!("契约只有 {words}；程序体要用 `{{` 开头"))),
            };
            out.push(Clause { kind, span: start.to(self.prev_end()) });
        }
    }

    fn path_lit(&mut self, word: &str) -> R<StrLit> {
        match self.peek() {
            Tok::Str(_) => {
                let t = self.bump();
                let Tok::Str(value) = t.tok else { unreachable!() };
                Ok(StrLit { value, span: t.span })
            }
            _ => Err(self.unexpected(&format!(" {word} 后面的路径，写成字符串，比如 \"/etc/ssh/sshd_config\""))),
        }
    }

    fn fact(&mut self) -> R<Ident> {
        let id = self.ident(" sees 后面的事实来源：ports 或 procs")?;
        if !matches!(id.name.as_str(), "ports" | "procs") {
            return Err(Diag::new(id.span, format!("sees 后面不认识 `{}`", id.name)).hint("节点采集好的事实只有两种：ports（监听端口）和 procs（进程）"));
        }
        Ok(id)
    }

    fn budget_item(&mut self) -> R<BudgetItem> {
        let word = self.ident(" steps 或 bytes")?;
        let kind = match word.name.as_str() {
            "steps" => BudgetKind::Steps,
            "bytes" => BudgetKind::Bytes,
            other => return Err(Diag::new(word.span, format!("预算里不认识 `{other}`")).hint("写成 budget steps 20_000, bytes 256K")),
        };
        match *self.peek() {
            Tok::Int(value) => {
                let end = self.bump().span;
                Ok(BudgetItem { kind, value, span: word.span.to(end) })
            }
            _ => Err(self.unexpected(&format!(" {} 的上限，一个整数", word.name))),
        }
    }

    /// 刚读完一对括号里的 `count` 项。`(x,)` 这种只有一个成员、却带着逗号的写法不收：
    /// 它在 Rust 里是单成员元组，在这里没有这种东西，悄悄当成 `x` 会让人误会。
    fn no_one_tuple(&self, count: usize, start: Span) -> R<()> {
        if count == 1 && self.i >= 2 && self.toks[self.i - 2].tok == Tok::Comma {
            return Err(Diag::new(start.to(self.prev_end()), "只有一个成员的元组没有用处").hint("去掉括号里的逗号"));
        }
        Ok(())
    }

    // ── 类型 ────────────────────────────────────────────────

    fn ty(&mut self) -> R<Type> {
        self.enter()?;
        let start = self.span();
        let kind = if self.eat(&Tok::LParen) {
            let items = self.list(Tok::RParen, " `)`", Self::ty)?;
            self.no_one_tuple(items.len(), start)?;
            TypeKind::Tuple(items)
        } else if self.eat(&Tok::LBracket) {
            // [Str; max 8]：成员的类型，分号，最多几个。
            const SHAPE: &str = "数组的类型写成 [Str; max 8]：成员的类型，分号，max 后面是最多几个";
            let item = self.ty()?;
            if !self.eat(&Tok::Semi) {
                return Err(self.unexpected(" `;`").hint(SHAPE));
            }
            if !matches!(self.peek(), Tok::Ident(word) if word == "max") {
                return Err(self.unexpected(" max").hint(SHAPE));
            }
            self.bump();
            let span = self.span();
            let Tok::Int(value) = *self.peek() else { return Err(self.unexpected(" max 后面的上限，一个整数").hint(SHAPE)) };
            self.bump();
            if !self.eat(&Tok::RBracket) {
                return Err(self.unexpected(" `]`").hint(SHAPE));
            }
            TypeKind::Array { item: Box::new(item), max: Max { value, span } }
        } else {
            let name = self.ident("一个类型")?;
            if !starts_upper(&name.name) {
                let d = Diag::new(name.span, format!("类型名 `{}` 要用大写字母开头", name.name));
                return Err(match name.name.as_str() {
                    "u8" | "byte" => d.hint("一个字节放在 Int 里（0 到 255）。缓冲区的成员可以是 Byte，一个只占一个字节：out: &mut [Byte; max 4K]"),
                    _ => d,
                });
            }
            let args = if self.eat(&Tok::Lt) { self.list(Tok::Gt, " `>`", Self::ty)? } else { Vec::new() };
            TypeKind::Named { name, args }
        };
        self.depth -= 1;
        Ok(Type { kind, span: start.to(self.prev_end()) })
    }

    // ── 块和语句 ────────────────────────────────────────────

    fn block(&mut self) -> R<Block> {
        self.enter()?;
        let open = self.expect(Tok::LBrace, " `{`")?;
        let mut stmts = Vec::new();
        let mut tail = None;
        loop {
            let start = self.span();
            match self.peek() {
                Tok::RBrace => break,
                Tok::Eof => return Err(Diag::new(open, "这个 `{` 没有对应的 `}`")),
                Tok::Semi => {
                    self.bump();
                }
                Tok::Let => stmts.push(self.let_stmt()?),
                Tok::For => stmts.push(self.for_stmt()?),
                // if、match、块出现在语句开头时自成一句，后面不用分号。
                Tok::If | Tok::Match | Tok::LBrace => {
                    let expr = self.primary()?;
                    if self.at(&Tok::RBrace) {
                        tail = Some(Box::new(expr));
                    } else {
                        self.eat(&Tok::Semi);
                        stmts.push(Stmt { span: expr.span, kind: StmtKind::Expr(expr) });
                    }
                }
                _ => {
                    let expr = self.expr()?;
                    let op = match self.peek() {
                        Tok::Eq => Some(AssignOp::Set),
                        Tok::PlusEq => Some(AssignOp::Add),
                        Tok::MinusEq => Some(AssignOp::Sub),
                        Tok::StarEq => Some(AssignOp::Mul),
                        _ => None,
                    };
                    if let Some(op) = op {
                        // `xs[i] = 值;`：改缓冲区里的一个成员。左边只能是「变量[下标]」。
                        let (target, index) = match expr.kind {
                            ExprKind::Path(mut segs) if segs.len() == 1 && !starts_upper(&segs[0].name) => (segs.remove(0), None),
                            ExprKind::Index { recv, index } => match recv.kind {
                                ExprKind::Path(mut segs) if segs.len() == 1 && !starts_upper(&segs[0].name) => (segs.remove(0), Some(*index)),
                                _ => return Err(Diag::new(recv.span, "要改成员的只能是一个变量").hint("写成 变量[下标] = 值;，变量是一个缓冲区：let mut xs: [Int; max 64] = [];")),
                            },
                            _ => return Err(Diag::new(expr.span, "赋值的左边只能是一个变量").hint("先用 let mut 声明变量，再给它赋值")),
                        };
                        if index.is_some() && op != AssignOp::Set {
                            let name = &target.name;
                            return Err(Diag::new(self.span(), "改缓冲区里的成员只能用 `=`").hint(format!("把新的值整个写出来：{name}[i] = {name}[i] + 1;")));
                        }
                        self.bump();
                        let value = self.expr()?;
                        self.semi()?;
                        let kind = match index {
                            Some(index) => StmtKind::Put { target, index, value },
                            None => StmtKind::Assign { target, op, value },
                        };
                        stmts.push(Stmt { span: start.to(self.prev_end()), kind });
                    } else if self.at(&Tok::RBrace) {
                        tail = Some(Box::new(expr));
                    } else {
                        self.semi()?;
                        stmts.push(Stmt { span: start.to(self.prev_end()), kind: StmtKind::Expr(expr) });
                    }
                }
            }
        }
        let close = self.bump().span;
        self.depth -= 1;
        Ok(Block { stmts, tail, span: open.to(close) })
    }

    fn semi(&mut self) -> R<()> {
        if self.eat(&Tok::Semi) {
            return Ok(());
        }
        let diag = Diag::new(self.prev_end(), "这一句后面少了分号 `;`");
        Err(match self.peek() {
            Tok::Reserved(word) => reserved(word, self.span()),
            Tok::Ident(_) | Tok::Int(_) | Tok::Str(_) => diag.hint(format!("分号后面才是下一句；如果这两部分本来是一个表达式，中间少了运算符（后面是{}）", self.got().trim_start())),
            _ => diag,
        })
    }

    fn let_stmt(&mut self) -> R<Stmt> {
        let start = self.bump().span;
        let mutable = self.eat(&Tok::Mut);
        let pat = self.pattern()?;
        if mutable && !matches!(pat.kind, PatKind::Bind(_)) {
            return Err(Diag::new(pat.span, "let mut 后面只能是一个变量名"));
        }
        let ty = if self.eat(&Tok::Colon) { Some(self.ty()?) } else { None };
        if !self.at(&Tok::Eq) {
            return Err(match self.peek() {
                Tok::Semi => Diag::new(self.prev_end(), "let 要同时给出初值").hint("写成 let 名字 = 初值;"),
                _ => self.unexpected(" `=`"),
            });
        }
        self.bump();
        let init = self.expr()?;
        let else_ = if self.eat(&Tok::Else) { Some(self.block()?) } else { None };
        self.semi()?;
        Ok(Stmt { span: start.to(self.prev_end()), kind: StmtKind::Let { mutable, pat, ty, init, else_ } })
    }

    fn for_stmt(&mut self) -> R<Stmt> {
        let start = self.bump().span;
        let pat = self.pattern()?;
        self.expect(Tok::In, " `in`")?;
        let first = self.expr()?;
        let iter = if self.eat(&Tok::DotDot) { Iter::Range { lo: first, hi: self.expr()? } } else { Iter::Expr(first) };
        let body = self.block()?;
        self.eat(&Tok::Semi);
        Ok(Stmt { span: start.to(body.span), kind: StmtKind::For { pat, iter, body } })
    }

    // ── 表达式 ──────────────────────────────────────────────
    // 优先级从低到高：|| ，&& ，比较，| ，& ，+ - ，* / % ，一元，后缀。
    // 和 Rust 一样，`mode & 0o002 != 0` 是 `(mode & 0o002) != 0`。

    fn expr(&mut self) -> R<Expr> {
        self.enter()?;
        let e = self.binary(0)?;
        self.depth -= 1;
        Ok(e)
    }

    fn binary(&mut self, level: usize) -> R<Expr> {
        const COMPARE: usize = 2;
        if level == BINARY_LEVELS {
            return self.unary();
        }
        let mut lhs = self.binary(level + 1)?;
        let mut compared = false;
        let mut links = 0;
        while let Some(op) = binop(level, self.peek()) {
            self.chain(&mut links)?;
            if level == COMPARE && compared {
                return Err(Diag::new(self.span(), "比较不能连着写").hint("拆成两个比较，用 && 连起来：a < b && b < c"));
            }
            compared = true;
            self.bump();
            let rhs = self.binary(level + 1)?;
            lhs = Expr { span: lhs.span.to(rhs.span), kind: ExprKind::Binary { op, lhs: Box::new(lhs), rhs: Box::new(rhs) } };
        }
        self.depth -= links;
        Ok(lhs)
    }

    fn unary(&mut self) -> R<Expr> {
        let op = match self.peek() {
            Tok::Bang => UnOp::Not,
            Tok::Minus => UnOp::Neg,
            _ => return self.postfix(),
        };
        self.enter()?;
        let start = self.bump().span;
        let expr = self.unary()?;
        self.depth -= 1;
        Ok(Expr { span: start.to(expr.span), kind: ExprKind::Unary { op, expr: Box::new(expr) } })
    }

    fn postfix(&mut self) -> R<Expr> {
        let mut e = self.primary()?;
        let mut links = 0;
        loop {
            match self.peek() {
                Tok::Dot => {
                    self.chain(&mut links)?;
                    self.bump();
                    if let Tok::Int(_) = self.peek() {
                        return Err(Diag::new(self.span(), "阶段一不支持 .0 这种取元组成员的写法").hint("用模式把元组拆开：let (a, b) = …;"));
                    }
                    let name = self.ident(" `.` 后面的方法名或字段名")?;
                    e = if self.eat(&Tok::LParen) {
                        let args = self.list(Tok::RParen, " `)`", Self::arg)?;
                        Expr { span: e.span.to(self.prev_end()), kind: ExprKind::MethodCall { recv: Box::new(e), name, args } }
                    } else {
                        Expr { span: e.span.to(name.span), kind: ExprKind::Field { recv: Box::new(e), name } }
                    };
                }
                Tok::LBracket => {
                    self.chain(&mut links)?;
                    self.bump();
                    if self.at(&Tok::RBracket) {
                        return Err(Diag::new(self.span(), "下标里要写取第几个").hint("从 0 数起：parts[0] 是第一个"));
                    }
                    let index = self.expr()?;
                    self.expect(Tok::RBracket, " `]`")?;
                    e = Expr { span: e.span.to(self.prev_end()), kind: ExprKind::Index { recv: Box::new(e), index: Box::new(index) } };
                }
                Tok::LParen => {
                    // 只认“名字(参数)”。`(f)(x)` 里的名字被括号包着（表达式比名字本身起得早），不算。
                    let callee = match e.kind {
                        ExprKind::Path(path) if path[0].span.start == e.span.start => path,
                        _ => return Err(Diag::new(self.span(), "只能调用有名字的函数").hint("阶段一没有闭包和函数值；写成 名字(参数)")),
                    };
                    self.bump();
                    let args = self.list(Tok::RParen, " `)`", Self::arg)?;
                    e = Expr { span: e.span.to(self.prev_end()), kind: ExprKind::Call { callee, args } };
                }
                _ => {
                    self.depth -= links;
                    return Ok(e);
                }
            }
        }
    }

    fn arg(&mut self) -> R<Arg> {
        let name = if matches!(self.peek(), Tok::Ident(_)) && *self.peek2() == Tok::Colon { Some(self.ident("参数名")?) } else { None };
        if name.is_some() {
            self.bump();
        }
        if self.at(&Tok::Amp) {
            const SHAPE: &str = "写成 add(&mut nodes, …)：&mut 后面直接写缓冲区的名字";
            let mark = self.lend_mark(SHAPE)?;
            let id = self.ident("缓冲区的名字").map_err(|d| d.hint(SHAPE))?;
            if !matches!(self.peek(), Tok::Comma | Tok::RParen) {
                return Err(Diag::new(self.span(), "借给函数的只能是整个缓冲区").hint(SHAPE));
            }
            let span = mark.to(id.span);
            return Ok(Arg { name, value: Expr { kind: ExprKind::Lend(id), span } });
        }
        Ok(Arg { name, value: self.expr()? })
    }

    fn primary(&mut self) -> R<Expr> {
        let start = self.span();
        let kind = match self.peek().clone() {
            Tok::Int(n) => {
                self.bump();
                ExprKind::Int(n)
            }
            Tok::Str(s) => {
                self.bump();
                ExprKind::Str(s)
            }
            Tok::True | Tok::False => ExprKind::Bool(self.bump().tok == Tok::True),
            Tok::Ident(name) if starts_upper(&name) && self.record_ahead() => self.record()?,
            Tok::Ident(_) => {
                let path = self.path()?;
                self.no_braces(&path, start.to(self.prev_end()))?;
                ExprKind::Path(path)
            }
            Tok::LParen => {
                self.bump();
                let mut items = Vec::new();
                let mut trailing_comma = false;
                while !self.eat(&Tok::RParen) {
                    items.push(self.expr()?);
                    trailing_comma = self.eat(&Tok::Comma);
                    if !trailing_comma {
                        self.expect(Tok::RParen, " `,` 或者 `)`")?;
                        break;
                    }
                }
                // (e) 只是加括号；(a, b) 和 () 才是元组。
                if items.len() == 1 && !trailing_comma {
                    let inner = items.remove(0);
                    return Ok(Expr { span: start.to(self.prev_end()), kind: inner.kind });
                }
                ExprKind::Tuple(items)
            }
            Tok::LBracket => {
                self.bump();
                // `[]` 读得进来：它只用来声明缓冲区（`let mut xs: [Int; max 64] = [];`），别处能不能用由类型那一层说。
                ExprKind::Array(self.list(Tok::RBracket, " `]`", Self::expr)?)
            }
            Tok::LBrace => ExprKind::Block(self.block()?),
            Tok::If => return self.if_expr(),
            Tok::Match => return self.match_expr(),
            Tok::Return => {
                self.bump();
                let value = if matches!(self.peek(), Tok::Semi | Tok::RBrace | Tok::Comma | Tok::Eof) { None } else { Some(Box::new(self.expr()?)) };
                ExprKind::Return(value)
            }
            Tok::Break => {
                self.bump();
                ExprKind::Break
            }
            Tok::Continue => {
                self.bump();
                ExprKind::Continue
            }
            Tok::For => return Err(Diag::new(start, "for 只能单独成句，不能当作一个值来用")),
            Tok::Let => return Err(Diag::new(start, "let 只能单独成句").hint("条件里要取值的话，先在上面写 let … else { … };")),
            Tok::Eq => return Err(Diag::new(start, "这里不能用 `=`").hint("比较是否相等用 `==`")),
            _ => return Err(self.unexpected("一个表达式")),
        };
        Ok(Expr { span: start.to(self.prev_end()), kind })
    }

    /// 现在是一个大写开头的名字。它后面是不是 `{ 名字:` 或者 `{ 名字,`——那就是在造一个 struct 的值。
    /// 花括号里以“名字加冒号”“名字加逗号”开头的，不会是一段代码，所以 `if x == None { … }` 不会认错。
    fn record_ahead(&self) -> bool {
        let at = |k: usize| &self.toks[(self.i + k).min(self.toks.len() - 1)].tok;
        *at(1) == Tok::LBrace && matches!(at(2), Tok::Ident(_)) && matches!(at(3), Tok::Colon | Tok::Comma)
    }

    /// `Kind::Name { text: x }`、`lex::Token { text: x }`：带着别的名字的，后面不能跟花括号里的成员。
    /// 前一种是把变体带的值起了名字，后一种是在类型前面写了模块名；两种都说清楚该怎么写，不让它落到“少了分号”上。
    fn no_braces(&self, path: &[Ident], at: Span) -> R<()> {
        let ahead = |k: usize| &self.toks[(self.i + k).min(self.toks.len() - 1)].tok;
        let named = *ahead(0) == Tok::LBrace && matches!(ahead(1), Tok::Ident(_)) && matches!(ahead(2), Tok::Colon | Tok::Comma);
        let [first, .., last] = path else { return Ok(()) };
        if !named || !starts_upper(&last.name) {
            return Ok(());
        }
        Err(if starts_upper(&first.name) {
            let whole: Vec<&str> = path.iter().map(|s| s.name.as_str()).collect();
            Diag::new(self.span(), "变体带的值没有名字").hint(format!("按位置写在括号里：{}(值, 值)。要有名字的话，另外定义一个 struct，让变体带上它", whole.join("::")))
        } else {
            Diag::new(at, format!("类型的名字前面不带 `{}::`", first.name)).hint(format!("别的文件里定义的类型要先引入：在文件的最前面写 use {0}::{{{1}}}; 用的地方直接写 {1} {{ 成员: 值 }}", first.name, last.name))
        })
    }

    /// `Token { kind: 1, text: word }`
    fn record(&mut self) -> R<ExprKind> {
        self.enter()?;
        let name = self.ident("类型的名字")?;
        self.bump();
        let fields = self.list(Tok::RBrace, " `}`", |p| {
            if p.at(&Tok::DotDot) {
                return Err(Diag::new(p.span(), "这里不能用 `..`").hint("造一个 struct 的值，每个成员都要写出来：名字: 值"));
            }
            let name = p.ident("成员的名字")?;
            if !p.at(&Tok::Colon) {
                return Err(Diag::new(p.prev_end(), format!("成员 `{}` 后面少了 `: 值`", name.name)).hint(format!("每个成员都写成 名字: 值，没有简写。变量也叫这个名字的话，写成 {0}: {0}", name.name)));
            }
            p.bump();
            Ok(FieldInit { name, value: p.expr()? })
        })?;
        self.depth -= 1;
        Ok(ExprKind::Record { name, fields })
    }

    fn path(&mut self) -> R<Vec<Ident>> {
        let mut segs = vec![self.ident("一个名字")?];
        while self.eat(&Tok::ColonColon) {
            if self.at(&Tok::Lt) {
                return Err(Diag::new(self.span(), "调用的时候不写类型参数").hint("去掉 `::<…>`。泛型函数的类型参数是哪一种，从给它的参数就看得出来"));
            }
            segs.push(self.ident(" `::` 后面的名字")?);
        }
        Ok(segs)
    }

    fn if_expr(&mut self) -> R<Expr> {
        self.enter()?;
        let start = self.bump().span;
        let cond = self.expr()?;
        if self.at(&Tok::Eq) {
            return Err(Diag::new(self.span(), "条件里不能赋值").hint("比较是否相等用 `==`"));
        }
        let then = self.block()?;
        let else_ = if self.eat(&Tok::Else) {
            Some(Box::new(match self.peek() {
                Tok::If => self.if_expr()?,
                Tok::LBrace => {
                    let block = self.block()?;
                    Expr { span: block.span, kind: ExprKind::Block(block) }
                }
                _ => return Err(self.unexpected(" else 后面的 `{` 或者 `if`")),
            }))
        } else {
            None
        };
        self.depth -= 1;
        Ok(Expr { span: start.to(self.prev_end()), kind: ExprKind::If { cond: Box::new(cond), then, else_ } })
    }

    fn match_expr(&mut self) -> R<Expr> {
        self.enter()?;
        let start = self.bump().span;
        let scrutinee = self.expr()?;
        let open = self.expect(Tok::LBrace, " `{`")?;
        let mut arms = Vec::new();
        loop {
            match self.peek() {
                Tok::RBrace => break,
                Tok::Eof => return Err(Diag::new(open, "这个 `{` 没有对应的 `}`")),
                _ => {}
            }
            let pat = self.pattern()?;
            let guard = if self.eat(&Tok::If) { Some(self.expr()?) } else { None };
            self.expect(Tok::FatArrow, " `=>`")?;
            // 以花括号、if、match 开头的一支，到它自己的 `}` 就完了，和语句一样：
            // 不然下一支要是以 `(` 或 `-` 开头，会被当成接着这一支往下写。
            let body = if matches!(self.peek(), Tok::LBrace | Tok::If | Tok::Match) {
                self.enter()?;
                let e = self.primary()?;
                self.depth -= 1;
                e
            } else {
                self.expr()?
            };
            let block_like = matches!(body.kind, ExprKind::Block(_) | ExprKind::If { .. } | ExprKind::Match { .. });
            arms.push(Arm { span: pat.span.to(body.span), pat, guard, body });
            if !self.eat(&Tok::Comma) && !block_like && !self.at(&Tok::RBrace) {
                return Err(Diag::new(self.prev_end(), "match 的这一支后面少了逗号 `,`"));
            }
        }
        if arms.is_empty() {
            return Err(Diag::new(open, "match 里一支都没有"));
        }
        self.bump();
        self.depth -= 1;
        Ok(Expr { span: start.to(self.prev_end()), kind: ExprKind::Match { scrutinee: Box::new(scrutinee), arms } })
    }

    // ── 模式 ────────────────────────────────────────────────

    fn pattern(&mut self) -> R<Pat> {
        self.enter()?;
        let first = self.pattern_one()?;
        let pat = if self.at(&Tok::Pipe) {
            let mut alts = vec![first];
            while self.eat(&Tok::Pipe) {
                alts.push(self.pattern_one()?);
            }
            Pat { span: alts[0].span.to(self.prev_end()), kind: PatKind::Or(alts) }
        } else {
            first
        };
        self.depth -= 1;
        Ok(pat)
    }

    fn pattern_one(&mut self) -> R<Pat> {
        let start = self.span();
        let kind = match self.peek().clone() {
            Tok::Underscore => {
                self.bump();
                PatKind::Wild
            }
            Tok::Int(value) => {
                self.bump();
                PatKind::Int { value, negative: false }
            }
            Tok::Minus => {
                self.bump();
                match *self.peek() {
                    Tok::Int(value) => {
                        self.bump();
                        PatKind::Int { value, negative: true }
                    }
                    _ => return Err(self.unexpected(" `-` 后面的数字")),
                }
            }
            Tok::Str(s) => {
                self.bump();
                PatKind::Str(s)
            }
            Tok::True | Tok::False => PatKind::Bool(self.bump().tok == Tok::True),
            Tok::LParen => {
                self.bump();
                let mut items = self.list(Tok::RParen, " `)`", Self::pattern)?;
                self.no_one_tuple(items.len(), start)?;
                if items.len() == 1 {
                    return Ok(Pat { span: start.to(self.prev_end()), kind: items.remove(0).kind });
                }
                PatKind::Tuple(items)
            }
            Tok::Ident(name) => {
                if starts_upper(&name) {
                    // 大写开头：变体，后面可以带括号里的子模式；或者一个 struct，后面是花括号里每个成员的子模式。
                    let mut path = self.path()?;
                    if path.len() == 1 && self.at(&Tok::LBrace) {
                        self.bump();
                        let fields = self.list(Tok::RBrace, " `}`", |p| {
                            if p.at(&Tok::DotDot) {
                                return Err(Diag::new(p.span(), "模式里不能用 `..` 略过成员").hint("每个成员都写上；用不到的写成 名字: _"));
                            }
                            let name = p.ident("成员的名字")?;
                            if !p.at(&Tok::Colon) {
                                return Err(Diag::new(p.prev_end(), format!("成员 `{}` 后面少了 `: 模式`", name.name)).hint(format!("每个成员都写成 名字: 模式，没有简写。要取出来就写 {0}: {0}，用不到就写 {0}: _", name.name)));
                            }
                            p.bump();
                            Ok(FieldPat { name, pat: p.pattern()? })
                        })?;
                        return Ok(Pat { span: start.to(self.prev_end()), kind: PatKind::Record { name: path.remove(0), fields } });
                    }
                    self.no_braces(&path, start.to(self.prev_end()))?;
                    let args = if self.eat(&Tok::LParen) { self.list(Tok::RParen, " `)`", Self::pattern)? } else { Vec::new() };
                    PatKind::Variant { path, args }
                } else {
                    let id = self.ident("一个名字")?;
                    match self.peek() {
                        Tok::ColonColon => {
                            return Err(Diag::new(id.span, format!("模式里的名字前面不带 `{}::`", id.name)).hint(format!("别的文件里定义的类型要先引入：在文件的最前面写 use {}::{{类型名}}; 模式里写成 类型名::变体名(…) 或者 类型名 {{ 成员: 模式 }}。自带的变体直接写：Ok(x)、Some(x)、None", id.name)));
                        }
                        Tok::LParen => {
                            return Err(Diag::new(id.span, format!("模式里的 `{}` 是小写开头，会被当成变量名", id.name)).hint("变体要大写开头，比如 Ok(x)、Some(x)、None"));
                        }
                        _ => PatKind::Bind(id),
                    }
                }
            }
            Tok::Reserved(word) => return Err(self.reserved_name(word)),
            Tok::Mut => return Err(Diag::new(start, "这里不能写 mut").hint("只有 let mut 名字 = … 这一种写法")),
            _ => return Err(self.unexpected("一个模式")),
        };
        Ok(Pat { span: start.to(self.prev_end()), kind })
    }
}

const BINARY_LEVELS: usize = 7;

/// 第 `level` 级（0 最低）上，这个记号是不是一个二元运算符。
fn binop(level: usize, tok: &Tok) -> Option<BinOp> {
    Some(match (level, tok) {
        (0, Tok::OrOr) => BinOp::Or,
        (1, Tok::AndAnd) => BinOp::And,
        (2, Tok::EqEq) => BinOp::Eq,
        (2, Tok::Ne) => BinOp::Ne,
        (2, Tok::Lt) => BinOp::Lt,
        (2, Tok::Le) => BinOp::Le,
        (2, Tok::Gt) => BinOp::Gt,
        (2, Tok::Ge) => BinOp::Ge,
        (3, Tok::Pipe) => BinOp::BitOr,
        (4, Tok::Amp) => BinOp::BitAnd,
        (5, Tok::Plus) => BinOp::Add,
        (5, Tok::Minus) => BinOp::Sub,
        (6, Tok::Star) => BinOp::Mul,
        (6, Tok::Slash) => BinOp::Div,
        (6, Tok::Percent) => BinOp::Rem,
        _ => return None,
    })
}

/// 用到了保留字：说清楚为什么现在不能用、该换成什么。
fn reserved(word: &str, span: Span) -> Diag {
    let (msg, hint) = match word {
        "while" | "loop" => (format!("阶段一没有 `{word}` 循环"), "每个循环都要有上界，几丁才能算出它一定会停。用 for：for line in text.lines() { … } 或 for i in 0..10 { … }"),
        "fn" => ("函数只能写在文件的最外层".to_string(), "把这个 fn 挪到 check 的外面，写在它前面或者后面；函数里面也不能再定义函数"),
        "unsafe" | "extern" => (format!("Wye 没有 `{word}`"), "不留后门：不能绕过检查，也不能内嵌别的语言"),
        "axiom" => ("公理只能写在文件的最外层".to_string(), "把它挪到 probe 的外面，写在前面或者后面：axiom fn 名字(text: Str max 64) -> Int budget steps 200;"),
        "use" => ("use 只能写在文件的最前面".to_string(), "引入别的文件里的函数：use 模块名::{函数名}; 写在第一个 fn 和 check 的前面"),
        "mod" => ("Wye 里不用 `mod`".to_string(), "只放函数的文件就是模块，文件名去掉 .wye 就是它的名字；要用它的函数，在文件的最前面写 use 模块名::{函数名};"),
        "pub" => ("Wye 里不用 `pub`".to_string(), "模块里的函数都能被别的文件引入，不用标出来。去掉 pub"),
        "struct" | "enum" => ("类型只能定义在文件的最外层".to_string(), "把这个定义挪到 check 和函数的外面，写在前面或者后面"),
        "impl" => ("Wye 的类型不带方法".to_string(), "自己定义的类型只是数据。要对它做什么，写成普通的函数：fn 名字(t: 类型, …) -> 类型 { … }"),
        "trait" | "type" | "const" | "static" => (format!("现在还不支持 `{word}`"), "一个文件里只有一项 check 和它用到的函数（fn）、类型（struct、enum）；这个词留给以后的版本"),
        "as" => ("阶段一没有 `as` 类型转换".to_string(), "数字只有一种整数类型，不需要转换"),
        _ => (format!("`{word}` 是保留字，不能用"), "这个词留给以后的版本；如果是想当变量名，换一个名字"),
    };
    Diag::new(span, msg).hint(hint)
}
