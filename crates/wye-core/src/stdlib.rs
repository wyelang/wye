//! 标准库的签名：程序能调用的全部函数、方法、变体、字段都在这里，没有别的。
//!
//! 这张表就是“不留后门”的落点：表里没有联网、执行命令、写文件内容的函数，所以写不出这些事。
//! 碰系统的函数只有八个，每个都写明了要什么权限（[`Func::needs`]）：六个只看，两个动手（[`Func::acts`]）。
//! 动手的那两个只有修复（`fix`）能调用，只会把权限位去掉（其他用户可写、SUID / SGID），做之前记下原样、可以撤回；
//! 真的改了就交出一份回执（`Change`），回执在每条路上都要恰好交代一次。
//! 其余的只做计算。要扫文字的函数另外按字节收费（[`Func::scans`]，价目表在 [`crate::cost`]）。
//! 以后每加一个函数，都要同时写明它要什么权限、扫不扫文字。
//!
//! 这里只有签名；实现在解释器里（`chitin-run` 的 `eval.rs` 和 `system.rs`）。

use crate::rules::MAX_ARRAY;
use crate::ty::Ty;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Func {
    FsRead,
    FsReadDir,
    FsExists,
    FsMode,
    HostListeners,
    HostProcs,
    FindingPass,
    FindingHit,
    FindingSkipped,
    StrLines,
    StrTrim,
    StrStartsWith,
    StrEndsWith,
    StrContains,
    StrSplit,
    StrSplitOnce,
    StrStripPrefix,
    StrParseInt,
    StrIsEmpty,
    StrEqIgnoreCase,
    SeqNth,
    ListenerLoopback,
    SeqCollect,
    ArrayLen,
    FsTighten,
    OutcomeDone,
    OutcomeNothing,
    OutcomeFailed,
    FsDemote,
    OutcomeReverted,
    ChangeWith,
    StrLen,
    StrSubstr,
}

pub struct Param {
    pub name: &'static str,
    pub ty: Ty,
    /// 调用时必须写上名字，比如 `max: 256K`。
    pub named: bool,
    /// 只能直接写字符串字面量，不能是算出来的值。
    /// 路径是这样（要看哪个文件，读程序就知道）；结论的说明也是这样（读到的内容不会出现在结论里）。
    pub literal: bool,
}

/// 一个函数要用到的权限。契约里没有声明，就不能调用。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Need {
    /// 读第一个参数指的那个文件的内容：契约里要有 `reads "路径"`。
    Read,
    /// 读第一个参数指的那个目录下每个文件的内容，不进子目录：契约里要有 `reads "路径/"`，结尾的 `/` 表示目录。
    Dir,
    /// 看第一个参数指的那个文件在不在、权限位是什么：`stats "路径"`，或者 `reads "路径"`。
    Stat,
    /// 看节点采集好的监听端口表：`sees ports`。
    Ports,
    /// 看节点采集好的进程表：`sees procs`。
    Procs,
    /// 去掉第一个参数指的那个文件的“其他用户可写”：契约里要有 `tightens "路径"`。只有修复能声明。
    Tighten,
    /// 去掉第一个参数指的那个文件的 SUID、SGID 位：契约里要有 `demotes "路径"`。只有修复能声明。
    Demote,
}

impl Need {
    /// 这是不是动手的权限。
    pub fn acts(self) -> bool {
        matches!(self, Need::Tighten | Need::Demote)
    }
}

impl Func {
    pub const ALL: [Func; 33] = [
        Func::FsRead,
        Func::FsReadDir,
        Func::FsExists,
        Func::FsMode,
        Func::HostListeners,
        Func::HostProcs,
        Func::FindingPass,
        Func::FindingHit,
        Func::FindingSkipped,
        Func::StrLines,
        Func::StrTrim,
        Func::StrStartsWith,
        Func::StrEndsWith,
        Func::StrContains,
        Func::StrSplit,
        Func::StrSplitOnce,
        Func::StrStripPrefix,
        Func::StrParseInt,
        Func::StrIsEmpty,
        Func::StrEqIgnoreCase,
        Func::SeqNth,
        Func::ListenerLoopback,
        Func::SeqCollect,
        Func::ArrayLen,
        Func::FsTighten,
        Func::OutcomeDone,
        Func::OutcomeNothing,
        Func::OutcomeFailed,
        Func::FsDemote,
        Func::OutcomeReverted,
        Func::ChangeWith,
        Func::StrLen,
        Func::StrSubstr,
    ];

    /// 核心表示里的名字。函数是 `fs::read`；方法是 `类型.方法`，比如 `Str.trim`。
    pub fn name(self) -> &'static str {
        match self {
            Func::FsRead => "fs::read",
            Func::FsReadDir => "fs::read_dir",
            Func::FsExists => "fs::exists",
            Func::FsMode => "fs::mode",
            Func::HostListeners => "host::listeners",
            Func::HostProcs => "host::procs",
            Func::FindingPass => "Finding::pass",
            Func::FindingHit => "Finding::hit",
            Func::FindingSkipped => "Finding::skipped",
            Func::StrLines => "Str.lines",
            Func::StrTrim => "Str.trim",
            Func::StrStartsWith => "Str.starts_with",
            Func::StrEndsWith => "Str.ends_with",
            Func::StrContains => "Str.contains",
            Func::StrSplit => "Str.split",
            Func::StrSplitOnce => "Str.split_once",
            Func::StrStripPrefix => "Str.strip_prefix",
            Func::StrParseInt => "Str.parse_int",
            Func::StrIsEmpty => "Str.is_empty",
            Func::StrEqIgnoreCase => "Str.eq_ignore_case",
            Func::SeqNth => "Seq.nth",
            Func::ListenerLoopback => "Listener.loopback",
            Func::SeqCollect => "Seq.collect",
            Func::ArrayLen => "Array.len",
            Func::FsTighten => "fs::tighten",
            Func::OutcomeDone => "Outcome::done",
            Func::OutcomeNothing => "Outcome::nothing",
            Func::OutcomeFailed => "Outcome::failed",
            Func::FsDemote => "fs::demote",
            Func::OutcomeReverted => "Outcome::reverted",
            Func::ChangeWith => "Change.with",
            Func::StrLen => "Str.len",
            Func::StrSubstr => "Str.substr",
        }
    }

    /// 方法的话，给出（挂在哪种类型上，方法名）；函数是 `None`。
    pub fn method(self) -> Option<(&'static str, &'static str)> {
        self.name().split_once('.')
    }

    /// 报错里怎么称呼它：函数是 `fs::read`，方法是 `.trim()`。
    pub fn title(self) -> String {
        match self.method() {
            Some((_, name)) => format!(".{name}()"),
            None => self.name().to_string(),
        }
    }

    /// 一个写对了的例子。
    pub fn usage(self) -> &'static str {
        match self {
            Func::FsRead => "fs::read(\"/路径\", max: 256K)",
            Func::FsReadDir => "fs::read_dir(\"/目录/\", max: 64K)",
            Func::FsExists => "fs::exists(\"/路径\")",
            Func::FsMode => "fs::mode(\"/路径\")",
            Func::HostListeners => "host::listeners()",
            Func::HostProcs => "host::procs()",
            Func::FindingPass => "Finding::pass()",
            Func::FindingHit => "Finding::hit(\"说明\")",
            Func::FindingSkipped => "Finding::skipped(\"说明\")",
            Func::StrLines => "text.lines()",
            Func::StrTrim => "text.trim()",
            Func::StrStartsWith => "text.starts_with(\"…\")",
            Func::StrEndsWith => "text.ends_with(\"…\")",
            Func::StrContains => "text.contains(\"…\")",
            Func::StrSplit => "text.split(\":\")",
            Func::StrSplitOnce => "text.split_once(\":\")",
            Func::StrStripPrefix => "text.strip_prefix(\"…\")",
            Func::StrParseInt => "text.parse_int()",
            Func::StrIsEmpty => "text.is_empty()",
            Func::StrEqIgnoreCase => "text.eq_ignore_case(\"…\")",
            Func::SeqNth => "text.split(\":\").nth(2)",
            Func::ListenerLoopback => "listener.loopback()",
            Func::SeqCollect => "text.split(\":\").collect(max: 8)",
            Func::ArrayLen => "parts.len()",
            Func::FsTighten => "fs::tighten(\"/路径\")",
            Func::OutcomeDone => "Outcome::done(change, \"说明\")",
            Func::OutcomeNothing => "Outcome::nothing(\"说明\")",
            Func::OutcomeFailed => "Outcome::failed(\"说明\")",
            Func::FsDemote => "fs::demote(\"/路径\")",
            Func::OutcomeReverted => "Outcome::reverted(change, \"说明\")",
            Func::ChangeWith => "first.with(second)",
            Func::StrLen => "text.len()",
            Func::StrSubstr => "text.substr(0, 4)",
        }
    }

    /// 它给出的是不是结论。
    pub fn concludes(self) -> bool {
        matches!(self, Func::FindingPass | Func::FindingHit | Func::FindingSkipped | Func::OutcomeDone | Func::OutcomeNothing | Func::OutcomeFailed | Func::OutcomeReverted)
    }

    /// 它会不会动手改东西。会的只有修复能调用，每一处在契约里写明，一次执行里最多做一次。
    /// 表里每个动手的函数都得有撤回的办法（解释器做之前记下原样），真的改了就交出一份回执：做不到这两条的不许加进来。
    pub fn acts(self) -> bool {
        matches!(self, Func::FsTighten | Func::FsDemote)
    }

    /// 只有修复（`fix`）里能用的：动手的函数、修复的结论、把两份回执并成一份。检查、探针、模块里写了它们，类型那一层就拒。
    pub fn fix_only(self) -> bool {
        self.acts() || matches!(self, Func::OutcomeDone | Func::OutcomeNothing | Func::OutcomeFailed | Func::OutcomeReverted | Func::ChangeWith)
    }

    /// 按字节看文字的那两个（S22）：有多少个字节、从第几个字节起取几个字节。取第几个字节写成下标（`text[i]`），不在这张表里。
    /// 用了它们的程序，程序包是带特性位的版本（[`crate::ir::VERSION_WITH_FLAGS`]）。
    pub fn bytes(self) -> bool {
        matches!(self, Func::StrLen | Func::StrSubstr)
    }

    /// 它要什么权限。`None` 是只做计算、碰不到系统的函数。
    pub fn needs(self) -> Option<Need> {
        match self {
            Func::FsRead => Some(Need::Read),
            Func::FsReadDir => Some(Need::Dir),
            Func::FsExists | Func::FsMode => Some(Need::Stat),
            Func::HostListeners => Some(Need::Ports),
            Func::HostProcs => Some(Need::Procs),
            Func::FsTighten => Some(Need::Tighten),
            Func::FsDemote => Some(Need::Demote),
            _ => None,
        }
    }

    /// 它扫不扫文字。扫的话，每次调用除了本身的一步，还要按扫过的字节数另外收费（见 [`crate::cost`]）：
    /// `Str` 的方法按接收者和参数里各段文字的长度加起来算；`Seq.nth`、`Seq.collect` 按这串值背后那段文字的长度算
    /// （一串值是边走边切出来的，取第 n 个、把它收成数组都要从头切起；端口表、进程表不是切出来的，不收）。
    ///
    /// 给解释器的约定：这些函数的实现必须是线性的；`split("")` 不切，整段文字当一项；
    /// 所以一段 n 字节的文字切出来最多 n + 1 项，各项的长度加起来不超过 n。
    pub fn scans(self) -> bool {
        match self {
            Func::StrLines | Func::StrTrim | Func::StrStartsWith | Func::StrEndsWith | Func::StrContains | Func::StrSplit | Func::StrSplitOnce | Func::StrStripPrefix | Func::StrParseInt | Func::StrEqIgnoreCase | Func::SeqNth | Func::SeqCollect => true,
            // `is_empty`、两种 `len` 只看长度，不扫。`substr` 只看两头各一个字节（是不是切在半个字符上），也不扫。
            Func::StrIsEmpty | Func::ListenerLoopback | Func::ArrayLen | Func::StrLen | Func::StrSubstr => false,
            Func::FsRead | Func::FsReadDir | Func::FsExists | Func::FsMode | Func::HostListeners | Func::HostProcs | Func::FsTighten | Func::FsDemote => false,
            Func::FindingPass | Func::FindingHit | Func::FindingSkipped | Func::OutcomeDone | Func::OutcomeNothing | Func::OutcomeFailed | Func::OutcomeReverted | Func::ChangeWith => false,
        }
    }

    /// 参数，不含方法的接收者。
    pub fn params(self) -> Vec<Param> {
        let p = |name: &'static str, ty: Ty| Param { name, ty, named: false, literal: false };
        let lit = |name: &'static str| Param { name, ty: Ty::Str, named: false, literal: true };
        match self {
            Func::FsRead | Func::FsReadDir => vec![lit("path"), Param { name: "max", ty: Ty::Int, named: true, literal: false }],
            Func::FsExists | Func::FsMode | Func::FsTighten | Func::FsDemote => vec![lit("path")],
            Func::FindingHit | Func::FindingSkipped | Func::OutcomeNothing | Func::OutcomeFailed => vec![lit("message")],
            // 带着回执的结论：先交回执，再写说明。
            Func::OutcomeDone | Func::OutcomeReverted => vec![p("change", Ty::Change), lit("message")],
            Func::ChangeWith => vec![p("other", Ty::Change)],
            Func::StrStartsWith | Func::StrStripPrefix => vec![p("prefix", Ty::Str)],
            Func::StrEndsWith => vec![p("suffix", Ty::Str)],
            Func::StrContains | Func::StrEqIgnoreCase => vec![p("text", Ty::Str)],
            Func::StrSplit | Func::StrSplitOnce => vec![p("sep", Ty::Str)],
            Func::SeqNth => vec![p("index", Ty::Int)],
            Func::StrSubstr => vec![p("start", Ty::Int), p("len", Ty::Int)],
            Func::SeqCollect => vec![Param { name: "max", ty: Ty::Int, named: true, literal: false }],
            Func::HostListeners | Func::HostProcs | Func::FindingPass | Func::StrLines | Func::StrTrim | Func::StrParseInt | Func::StrIsEmpty | Func::ListenerLoopback | Func::ArrayLen | Func::StrLen => Vec::new(),
        }
    }

    /// 返回类型。`Seq<T>.nth` 的返回类型跟着接收者走，所以要把接收者的类型给进来。
    /// `Seq<T>.collect` 的还要看 `max:` 写的是多少，这里给不出来（给的是 `Never`），用 [`collected`]。
    pub fn ret(self, recv: Option<&Ty>) -> Ty {
        match self {
            Func::FsRead => Ty::result(Ty::Str, Ty::FsError),
            // 每个文件一项：（文件名，内容）。读不了的那一个，它自己是 `Err`，不影响别的，也不会悄悄少一项。
            Func::FsReadDir => Ty::result(Ty::seq(Ty::Tuple(vec![Ty::Str, Ty::result(Ty::Str, Ty::FsError)])), Ty::FsError),
            Func::FsMode => Ty::result(Ty::Int, Ty::FsError),
            // 真的改了：一份回执。本来就是好的、什么都没动：`None`。改不了：为什么。
            Func::FsTighten | Func::FsDemote => Ty::result(Ty::option(Ty::Change), Ty::FsError),
            Func::ChangeWith => Ty::Change,
            Func::FsExists | Func::StrStartsWith | Func::StrEndsWith | Func::StrContains | Func::StrIsEmpty | Func::StrEqIgnoreCase | Func::ListenerLoopback => Ty::Bool,
            Func::HostListeners => Ty::seq(Ty::Listener),
            Func::HostProcs => Ty::seq(Ty::Proc),
            Func::FindingPass | Func::FindingHit | Func::FindingSkipped => Ty::Finding,
            Func::OutcomeDone | Func::OutcomeNothing | Func::OutcomeFailed | Func::OutcomeReverted => Ty::Outcome,
            Func::StrLines | Func::StrSplit => Ty::seq(Ty::Str),
            Func::StrTrim => Ty::Str,
            Func::StrSplitOnce => Ty::option(Ty::Tuple(vec![Ty::Str, Ty::Str])),
            // 越出去了、切在半个字符上，都是 `None`。
            Func::StrStripPrefix | Func::StrSubstr => Ty::option(Ty::Str),
            Func::StrParseInt => Ty::option(Ty::Int),
            Func::SeqNth => match recv {
                Some(Ty::Seq(item)) => Ty::option((**item).clone()),
                _ => Ty::Never,
            },
            Func::SeqCollect => Ty::Never,
            Func::ArrayLen | Func::StrLen => Ty::Int,
        }
    }
}

/// `一串值.collect(max: N)` 交出来的类型：`Option<[T; max N]>`——这串值不止 N 个就是 `None`，不会悄悄只收前 N 个。
/// 成员要是数据（[`Ty::is_data`]），N 在 1 到 [`MAX_ARRAY`] 之间；不是的话给不出类型。
pub fn collected(recv: &Ty, max: i64) -> Option<Ty> {
    match recv {
        Ty::Seq(item) if item.is_data() && (1..=i64::from(MAX_ARRAY)).contains(&max) => Some(Ty::option(Ty::array((**item).clone(), max as u32))),
        _ => None,
    }
}

/// 按 `fs::read` 这样的名字找函数。
pub fn function(path: &str) -> Option<Func> {
    Func::ALL.into_iter().find(|f| f.method().is_none() && f.name() == path)
}

/// 检查里能调用的函数的名字（不含方法）。报错里列给人看的就是它，所以不带只有修复能用的那几个。
pub fn functions() -> Vec<&'static str> {
    Func::ALL.into_iter().filter(|f| f.method().is_none() && !f.fix_only()).map(Func::name).collect()
}

/// 修复里另外能调用的那几个。
pub fn fix_functions() -> Vec<&'static str> {
    Func::ALL.into_iter().filter(|f| f.fix_only()).map(Func::name).collect()
}

/// `recv` 这种值有没有叫 `name` 的方法。
pub fn method(recv: &Ty, name: &str) -> Option<Func> {
    Func::ALL.into_iter().find(|f| f.method() == Some((recv.head(), name)))
}

/// `recv` 这种值的全部方法名。
pub fn methods_of(recv: &Ty) -> Vec<&'static str> {
    Func::ALL.into_iter().filter_map(Func::method).filter(|(owner, _)| *owner == recv.head()).map(|(_, name)| name).collect()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Variant {
    Some,
    None,
    Ok,
    Err,
    FsNotFound,
    FsDenied,
    FsTooBig,
    FsNotFile,
    FsOther,
    /// 程序自己定义的类型的第几种情况（S23）。是哪个类型的，看这个值（或者被对的那个值）的类型。
    /// 不在 [`Variant::ALL`] 里，按名字也找不到：名字是程序自己起的，只有前端知道。
    Of(u32),
}

impl Variant {
    /// 语言自带的那几个。
    pub const ALL: [Variant; 9] = [Variant::Some, Variant::None, Variant::Ok, Variant::Err, Variant::FsNotFound, Variant::FsDenied, Variant::FsTooBig, Variant::FsNotFile, Variant::FsOther];

    /// 源程序里的写法。
    pub fn name(self) -> &'static str {
        match self {
            Variant::Some => "Some",
            Variant::None => "None",
            Variant::Ok => "Ok",
            Variant::Err => "Err",
            Variant::FsNotFound => "FsError::NotFound",
            Variant::FsDenied => "FsError::Denied",
            Variant::FsTooBig => "FsError::TooBig",
            Variant::FsNotFile => "FsError::NotFile",
            Variant::FsOther => "FsError::Other",
            Variant::Of(_) => "自己定义的变体",
        }
    }

    /// 它是哪种类型的变体。
    pub fn owner(self) -> &'static str {
        match self {
            Variant::Some | Variant::None => "Option",
            Variant::Ok | Variant::Err => "Result",
            Variant::Of(_) => "自己定义的类型",
            _ => "FsError",
        }
    }

    /// 带几个成员。自己定义的要看是哪个类型（[`Variant::fields`]），这里说不出来。
    pub fn arity(self) -> usize {
        match self {
            Variant::Some | Variant::Ok | Variant::Err => 1,
            _ => 0,
        }
    }

    pub fn lookup(path: &str) -> Option<Variant> {
        Variant::ALL.into_iter().find(|v| v.name() == path)
    }

    /// 它是 `ty` 的变体的话，给出各个成员的类型；不是就是 `None`。
    pub fn fields(self, ty: &Ty) -> Option<Vec<Ty>> {
        match (self, ty) {
            (Variant::Some, Ty::Option(t)) => Some(vec![(**t).clone()]),
            (Variant::None, Ty::Option(_)) => Some(Vec::new()),
            (Variant::Ok, Ty::Result(t, _)) => Some(vec![(**t).clone()]),
            (Variant::Err, Ty::Result(_, e)) => Some(vec![(**e).clone()]),
            (Variant::Of(k), Ty::Def(d)) => d.variants().get(k as usize).map(|v| v.fields.clone()),
            (Variant::Of(_), _) => None,
            (v, Ty::FsError) if v.owner() == "FsError" => Some(Vec::new()),
            _ => None,
        }
    }

    /// `ty` 的全部变体；`ty` 不是枚举就是空的。
    pub fn of(ty: &Ty) -> Vec<Variant> {
        match ty {
            Ty::Def(d) => (0..d.variants().len() as u32).map(Variant::Of).collect(),
            _ => Variant::ALL.into_iter().filter(|v| v.fields(ty).is_some()).collect(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Field {
    ListenerPort,
    ListenerProcess,
    ProcName,
    ProcPid,
    /// 程序自己定义的 struct 的第几个成员（S23）。不在 [`Field::ALL`] 里，按名字也找不到。
    Part(u32),
}

impl Field {
    /// 语言自带的那几个。
    pub const ALL: [Field; 4] = [Field::ListenerPort, Field::ListenerProcess, Field::ProcName, Field::ProcPid];

    /// 核心表示里的名字：`Listener.port`。
    pub fn name(self) -> &'static str {
        match self {
            Field::ListenerPort => "Listener.port",
            Field::ListenerProcess => "Listener.process",
            Field::ProcName => "Proc.name",
            Field::ProcPid => "Proc.pid",
            Field::Part(_) => "自己定义的成员",
        }
    }

    /// 语言自带的字段是什么类型。自己定义的成员要看是哪个类型，用 [`Field::of`]。
    pub fn ty(self) -> Ty {
        match self {
            Field::ListenerPort | Field::ProcPid => Ty::Int,
            Field::ListenerProcess | Field::ProcName => Ty::Str,
            Field::Part(_) => Ty::Never,
        }
    }

    /// 从 `recv` 这种值上取这个字段，取出来的是什么类型；`recv` 没有这个字段就是 `None`。
    /// 自己定义的类型只有 struct（只有一种情况的）能按成员取。
    pub fn of(self, recv: &Ty) -> Option<Ty> {
        match (self, recv) {
            (Field::Part(i), Ty::Def(d)) => d.only()?.fields.get(i as usize).cloned(),
            (Field::Part(_), _) => None,
            (f, recv) => (f.parts().0 == recv.head()).then(|| f.ty()),
        }
    }

    fn parts(self) -> (&'static str, &'static str) {
        self.name().split_once('.').unwrap_or((self.name(), ""))
    }
}

/// `recv` 这种值有没有叫 `name` 的字段。
pub fn field(recv: &Ty, name: &str) -> Option<Field> {
    Field::ALL.into_iter().find(|f| f.parts() == (recv.head(), name))
}

/// `recv` 这种值的全部字段名。
pub fn fields_of(recv: &Ty) -> Vec<&'static str> {
    Field::ALL.into_iter().map(Field::parts).filter(|(owner, _)| *owner == recv.head()).map(|(_, name)| name).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_name_is_unique_and_finds_itself() {
        for (i, f) in Func::ALL.into_iter().enumerate() {
            assert!(Func::ALL.into_iter().skip(i + 1).all(|g| g.name() != f.name()), "{}", f.name());
            assert!(f.usage().contains(f.method().map_or(f.name(), |(_, m)| m)), "{}: the usage example should show the call", f.name());
            if f.method().is_none() {
                assert_eq!(function(f.name()), Some(f));
            }
        }
        for v in Variant::ALL {
            assert_eq!(Variant::lookup(v.name()), Some(v));
        }
        assert_eq!(method(&Ty::Str, "trim"), Some(Func::StrTrim));
        assert_eq!(method(&Ty::seq(Ty::Int), "nth").map(|f| f.ret(Some(&Ty::seq(Ty::Int)))), Some(Ty::option(Ty::Int)));
        assert_eq!(method(&Ty::Int, "trim"), None);
        assert_eq!(field(&Ty::Listener, "port"), Some(Field::ListenerPort));
        assert_eq!(field(&Ty::Proc, "port"), None);
        assert_eq!(Variant::of(&Ty::option(Ty::Int)), [Variant::Some, Variant::None]);
        assert_eq!(Variant::of(&Ty::FsError).len(), 5);
        assert!(Variant::of(&Ty::Int).is_empty());
        assert_eq!((Field::ListenerPort.of(&Ty::Listener), Field::ListenerPort.of(&Ty::Proc), Field::ProcName.of(&Ty::Proc)), (Some(Ty::Int), None, Some(Ty::Str)));
    }

    /// 自己定义的类型：变体和成员按位置认，是哪个类型的看值的类型。
    #[test]
    fn a_defined_type_brings_its_own_variants_and_fields() {
        use crate::ty::{TypeDef, VariantDef};
        let v = |fields: Vec<Ty>| VariantDef { name: String::new(), fields, names: Vec::new() };
        let token = Ty::def(TypeDef::new(0, "Token", true, vec![v(vec![Ty::Int, Ty::Str])]).unwrap());
        let lex = Ty::def(TypeDef::new(1, "Lex", false, vec![v(vec![token.clone()]), v(vec![Ty::Int, Ty::Int]), v(Vec::new())]).unwrap());
        assert_eq!(Variant::of(&lex), [Variant::Of(0), Variant::Of(1), Variant::Of(2)]);
        assert_eq!(Variant::of(&token), [Variant::Of(0)]);
        assert_eq!(Variant::Of(0).fields(&lex), Some(vec![token.clone()]));
        assert_eq!(Variant::Of(1).fields(&lex), Some(vec![Ty::Int, Ty::Int]));
        assert_eq!(Variant::Of(2).fields(&lex), Some(Vec::new()));
        assert_eq!((Variant::Of(3).fields(&lex), Variant::Of(0).fields(&Ty::option(Ty::Int)), Variant::Some.fields(&lex), Variant::FsOther.fields(&lex)), (None, None, None, None));
        // 成员只有 struct 能取；enum 的、别的类型的都取不了。
        assert_eq!((Field::Part(0).of(&token), Field::Part(1).of(&token), Field::Part(2).of(&token)), (Some(Ty::Int), Some(Ty::Str), None));
        assert_eq!((Field::Part(0).of(&lex), Field::Part(0).of(&Ty::Tuple(vec![Ty::Int, Ty::Int])), Field::ProcPid.of(&token)), (None, None, None));
        // 按名字找不到它们：名字只有前端知道。
        assert!(Variant::lookup(Variant::Of(0).name()).is_none() && field(&token, "kind").is_none() && method(&token, "len").is_none());
    }

    /// 这张表是后门的反面：里面不该有能写内容、能删东西、能联网、能执行命令的名字。
    #[test]
    fn nothing_in_the_library_can_change_or_reach_out() {
        for f in Func::ALL {
            let name = f.name().to_ascii_lowercase();
            for bad in ["write", "remove", "delete", "create", "exec", "spawn", "run", "net", "http", "connect", "send", "env", "open"] {
                assert!(!name.contains(bad), "{name}");
            }
        }
        assert_eq!(functions(), ["fs::read", "fs::read_dir", "fs::exists", "fs::mode", "host::listeners", "host::procs", "Finding::pass", "Finding::hit", "Finding::skipped"]);
        assert_eq!(fix_functions(), ["fs::tighten", "Outcome::done", "Outcome::nothing", "Outcome::failed", "fs::demote", "Outcome::reverted", "Change.with"]);
    }

    /// 会动手的函数就这两个。它们只会去掉权限位（其他用户可写；SUID、SGID），路径是写死的，
    /// 交出来的是一份回执（真的改了）、`None`（本来就是好的）或者为什么改不了。
    /// 往这里加名字之前：它得有撤回的办法，得进契约、进卡片，解释器得在做之前记下原样，改了就得交出回执。
    #[test]
    fn the_only_things_that_act_are_tighten_and_demote() {
        let acting: Vec<_> = Func::ALL.into_iter().filter(|f| f.acts()).map(Func::name).collect();
        assert_eq!(acting, ["fs::tighten", "fs::demote"]);
        for f in Func::ALL.into_iter().filter(|f| f.acts()) {
            assert!(f.needs().is_some() && f.method().is_none() && !f.scans() && !f.concludes(), "{}", f.name());
            assert_eq!(f.ret(None), Ty::result(Ty::option(Ty::Change), Ty::FsError), "{}", f.name());
        }
        // 动手的权限只有动手的函数要；看的函数一个都不要它。
        assert!(Func::ALL.into_iter().all(|f| f.acts() == f.needs().is_some_and(Need::acts)));
    }

    /// 回执只有动手的函数交得出来；收它的只有三个：留下改动的结论、改回去的结论、把两份并成一份。
    /// 别的函数都不收、不交要恰好用一次的值——所以一份回执走不到别处去，只能走到结论里。
    #[test]
    fn a_receipt_only_comes_from_acting_and_only_goes_into_an_outcome() {
        let gives: Vec<_> = Func::ALL.into_iter().filter(|f| f.ret(Some(&Ty::Change)).once() && !f.concludes()).map(Func::name).collect();
        assert_eq!(gives, ["fs::tighten", "fs::demote", "Change.with"]);
        let takes: Vec<_> = Func::ALL.into_iter().filter(|f| f.params().iter().any(|p| p.ty.once()) || f.method().is_some_and(|(owner, _)| owner == "Change")).map(Func::name).collect();
        assert_eq!(takes, ["Outcome::done", "Outcome::reverted", "Change.with"]);
        // 收了回执的，交出来的也是要恰好用一次的值：回执不会在一次调用里消失。
        for f in [Func::OutcomeDone, Func::OutcomeReverted, Func::ChangeWith] {
            assert!(f.ret(Some(&Ty::Change)).once() && f.fix_only(), "{}", f.name());
        }
        // “什么都没改”的两种结论不收回执：手里还有回执的时候说不了这两句。
        assert!(Func::OutcomeNothing.params().iter().chain(&Func::OutcomeFailed.params()).all(|p| !p.ty.once()));
    }

    /// 碰系统的函数就这八个（六个看，两个动手），每个都要权限；别的函数一个都不要，因为它们碰不到系统。
    #[test]
    fn every_function_that_touches_the_system_needs_a_permission() {
        let needy: Vec<_> = Func::ALL.into_iter().filter_map(|f| f.needs().map(|n| (f.name(), n))).collect();
        assert_eq!(needy, [("fs::read", Need::Read), ("fs::read_dir", Need::Dir), ("fs::exists", Need::Stat), ("fs::mode", Need::Stat), ("host::listeners", Need::Ports), ("host::procs", Need::Procs), ("fs::tighten", Need::Tighten), ("fs::demote", Need::Demote)]);
        for f in Func::ALL {
            let params = f.params();
            let literal: Vec<_> = params.iter().filter(|p| p.literal).map(|p| p.name).collect();
            match f.needs() {
                // 要文件权限的函数：第一个参数就是路径，而且只能是字面量。
                Some(Need::Read | Need::Dir | Need::Stat | Need::Tighten | Need::Demote) => assert!(params[0].name == "path" && params[0].ty == Ty::Str && literal == ["path"], "{}", f.name()),
                Some(Need::Ports | Need::Procs) => assert!(params.is_empty(), "{}", f.name()),
                // 结论的说明只能是字面量，而且是最后一个参数；别的函数没有这种参数。
                None if f.concludes() && f != Func::FindingPass => assert!(literal == ["message"] && params.last().is_some_and(|p| p.literal), "{}", f.name()),
                None => assert!(literal.is_empty(), "{}", f.name()),
            }
            // 方法都不碰系统：只有 `fs::`、`host::` 开头的函数才碰。
            assert_eq!(f.needs().is_some(), f.name().starts_with("fs::") || f.name().starts_with("host::"), "{}", f.name());
        }
    }

    /// 拿到一段文字的方法都要按字节收费，例外是只看长度的 `is_empty`、`len`，和只看两头的 `substr`；碰系统的函数另有收法。
    #[test]
    fn every_method_that_walks_a_text_is_charged_for_it() {
        let free: Vec<_> = Func::ALL.into_iter().filter(|f| f.name().starts_with("Str.") && !f.scans()).map(Func::name).collect();
        assert_eq!(free, ["Str.is_empty", "Str.len", "Str.substr"]);
        assert_eq!(Func::ALL.into_iter().filter(|f| f.bytes()).map(Func::name).collect::<Vec<_>>(), ["Str.len", "Str.substr"]);
        let others: Vec<_> = Func::ALL.into_iter().filter(|f| !f.name().starts_with("Str.") && f.scans()).map(Func::name).collect();
        assert_eq!(others, ["Seq.nth", "Seq.collect"]);
        assert!(Func::ALL.into_iter().all(|f| !(f.scans() && f.needs().is_some())));
    }
}
