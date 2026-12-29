# Wye (the Y language)

> **This is a translation.** The Chinese [README.md](README.md) is the original and is updated first; if the two disagree, the Chinese one is right. Compiler diagnostics, the permission card, code comments and test names are in Chinese today.
>
> Spoken name: Y. Written name, command line and package names: Wye (`wye`, `.wye`). The checker that runs on each node is called Chitin.
> Everything in sections 3, 4 and 5 is implemented unless it is marked "planned" or "stage two". "Current state" at the end describes what the code actually does.

**To just use it:** the documentation is at <https://wyelang.com/docs/> (install, a ten-minute start, the language, the standard library, errors and their fixes, how to have a model write Wye). It is in Chinese; an index for AI assistants is at <https://wyelang.com/llms.txt>. This file is the design document: why it is built this way, the rules in full, and what the code actually does.

If you are here to find holes: start with [TRUSTED_BASE.en.md](TRUSTED_BASE.en.md) (what has to be trusted, line counts, known holes), then section 4 (the rules) and `crates/chitin`. Nobody outside the project has audited this yet. Please report a program that Chitin admits and should not through the repository's private vulnerability reporting ("Security" tab), or open an issue if it is not sensitive.

## 1. The problem

You want a model to write a security check from a one-sentence request, and you cannot trust the code it writes. The safe answer is to not let it write code at all: let it pick one of a few fixed kinds of check and fill in a piece of JSON, which a read-only interpreter on the node executes. That is how the forge in Spine (our server security system; the forge is where it makes its own check tools) used to work.

That is safe, and that is where its expressiveness ends. "Is password login enabled in sshd, not counting commented-out lines" cannot be written: `file_contains` matches text verbatim and cannot tell a live configuration line from a commented one.

Wye lets the model write a real program while keeping the original guarantees. A program carries a contract, and Chitin, on the node, mechanically checks that the program keeps its contract before running it. Stage one guarantees three things, and these three are all we claim:

- **Stays within its permissions**: it touches only the files, the listener table and the process table named in its contract. It does not write, use the network or execute commands.
- **Stops**: it does not crash and always terminates.
- **Stays within its budget**: steps and memory do not exceed the limits written in the contract.

**It does not guarantee that the result is right.** Whether the conclusion a program reaches is correct is out of scope for stage one (section 6).

The above is about checks, which look and change nothing. A program that acts is a different kind (a fix, S15, see 4.8): the actions it can take are written in its contract too, and today there is one. For a fix, "within permissions" means that apart from the changes its contract spells out, it can change nothing.

The end goal is a complete systems language. The risk of starting small is ending up with a throwaway configuration language, so four rules have held since day one:

1. **The core is designed as a systems language**: no garbage collector, no runtime, semantics that do not depend on an interpreter. The small language is a strict subset of the full one.
2. **Contracts and the checker stay; back ends can change**: interpret first, then generate Rust, then our own back end. Existing programs and contracts do not change when the back end does.
3. **No back doors**: no embedded Rust, no function that can run an arbitrary command.
4. **Finding a proof and checking a proof are separate**: finding may be slow and untrusted; the node runs only a small checker written in pure Rust.

## 2. An example

`examples/07_ssh_password_login.wye` (the strings are Chinese in the real file; translated here):

```rust
// The old format cannot do this: file_contains matches verbatim and cannot tell a live line from a commented one.
check ssh_password_login() -> Finding
    reads  "/etc/ssh/sshd_config"
    budget steps 6_000_000, bytes 256K
    total
{
    let Ok(text) = fs::read("/etc/ssh/sshd_config", max: 256K) else {
        return Finding::skipped("cannot read the file");
    };
    for line in text.lines() {
        let line = line.trim();
        if line.starts_with("PasswordAuthentication") && line.ends_with("yes") {
            return Finding::hit("sshd allows password login");
        }
    }
    Finding::pass()
}
```

Everything between `check` and `{` is the contract, and it is the only part a person has to read: reads one file, at most six million steps, reads in at most 256K, always terminates. The braces hold the program; a machine checks that it keeps the contract above.

Six million is not a guess. Against the worst possible file (256K of nothing but newlines) this program needs 5,615,718 steps; the arithmetic is in 4.4. A step is small: one action of the interpreter, or scanning 64 bytes.

## 3. Syntax v0 (implemented)

The surface stays close to Rust: models know it, and nothing has to change when this grows into a systems language. v0 accepts only the subset the forge needs. Everything else is either a reserved word or an error that says what to write instead.

### 3.1 Overall

- A `.wye` file holds exactly one `check` (or exactly one `probe`, see 4.7; or exactly one `fix`, see 4.8), plus the functions and types it uses; at the very top it may have `use` lines that bring in functions and types from other files. One tool does one check, as in the old forge.
- `check name() -> Type contract { body }`. No parameters; the name starts with a lowercase letter.
- Fixes (S15): `fix name() -> Outcome contract { body }`. It looks like a `check`; the difference is that it acts, and the actions it can take are written in the contract under `tightens` and `demotes` (4.8).
- Functions: `fn name(param: Type, …) -> Type { body }`. Written before or after the `check`, and only at the top level of the file. A function may carry a contract of its own: `max` after a parameter, `requires` and `ensures` after the return type. What a function can and cannot do is in 4.1.
- Generic functions (S16): `fn name<T>(param: Option<T>, …) -> T { body }`. `T` stands for some kind of data; nothing is written at the call, and which kind it is is read off the arguments (4.1). A type parameter may have one bound (S17): `<T: Eq>`, and values of that type can then be compared with `==` and `!=` inside the function. It is the only bound there is.
- Axioms (S16): `axiom fn name(param: Type, …) -> Type budget steps N;`. A head with no body: the body is code outside the program and has not been checked. Only in the file of a probe, at the top level like a function (4.9). If the value handed back contains text (S17), how long it can be is written after the return type: `-> Option<Str> max 255`.
- Types of your own (S23): `struct Name { member: Type, … }` is a few named members side by side; `enum Name { Variant, Variant(Type, …) }` is one of several cases, each of which may carry values. Like functions they are written at the top level of the file, before or after the `check`. They are data and nothing more: no methods, no type parameters, and a type cannot contain itself (4.1).
- Modules: **a file that holds only functions and types is a module** (types since S23), and its name is the file name without `.wye`. Another file writes `use text::{field, key_value};` at the very top (the braces may be dropped when bringing in a single function) and then calls those functions by name, exactly like functions of its own. What follows `use` is a single word (lowercase letters, digits, underscore); a path cannot be written. Whoever calls the checker finds modules by name; the command line looks for `name.wye` in the same directory. Types are brought in here too, inside the same braces: `use group::{Line, parse};`. There is no `*`, no renaming, no nesting and no `pub`: every function and every type of a module can be brought in, and whatever is brought in must be used. The rules are in 4.1.
- A source file is at most 64 KB and the syntax tree at most 64 levels deep (each parenthesis, block, pattern or type nesting is a level; so is each link in a chain of operators or method calls). Anything over is rejected. The parser and the later layers are recursive, and this limit is what guarantees no input can overflow the stack. They also do not borrow the caller's stack: each runs on its own 16 MB thread (`wye_syntax::stack`), because an unoptimised build needs nearly 1.5 MB at the depth limit and the Windows main thread has 1 MB.
- Only `//` line comments. No `/* */`.
- Names use ASCII letters, digits and underscore. **An initial capital means a type or a variant; an initial lowercase letter means a variable or a function.** That is how `Ok(x)` or `None` in a pattern is told apart from a new variable, with no symbol table. The name of a type of your own has at least two letters: a single capital letter is kept for type parameters.

### 3.2 The contract

It sits between the return type and `{`, in any order. These words are keywords only in that position; in the body they are ordinary names (`let total = 0` is too common to forbid).

| Clause | Meaning |
|---|---|
| `reads "path", "path"` | May read the contents of these files |
| `stats "path", "path"` | May only see whether these files exist and what their mode bits are; cannot read contents |
| `tightens "path", "path"` | Only a `fix` may write it (S15): may remove "writable by others" from these files. Nothing else can be changed (4.8) |
| `demotes "path", "path"` | Only a `fix` may write it (S18): may remove the SUID and SGID bits from these files. The same file cannot also be under `tightens` (4.8) |
| `sees ports` / `sees procs` | May look at the listener table / process table the node collects each round. The check itself never touches the network or scans `/proc` |
| `budget steps N, bytes N` | At most this many steps and this many bytes of memory (file content read in, plus arrays and buffers, those supplied from outside included). `steps` is mandatory; a check that reads files or uses arrays must also write `bytes` (4.4) |
| `total` | Does not crash, always terminates. Mandatory (4.3) |

`budget` and `total` may each appear once. The same path twice in `reads` (or `stats`), or the same item twice in `sees`, is rejected. `writes`, `net`, `exec` and the like are rejected with a message saying checks are read-only (they are rejected on a `fix` too: the only actions a fix can declare are `tightens` and `demotes`); `tightens` or `demotes` on a `check` or a `probe` is rejected. `requires` and `ensures` are the contract of a function (4.1) and are rejected on a `check`: a `check` has no parameters and hands back no data.

How a path must be written, and how exactly the contract and the program must match, is in 4.2.

### 3.3 Statements and expressions

- `let pattern = value;`, `let mut name = value;`, `let pattern: Type = value;`
- `let pattern = value else { … };`: if the pattern does not match, take the `else`. This is the main way to handle "cannot read" and "no such item".
- `for pattern in value { … }`, `for i in low..high { … }`. **There is only `for`; no `while`, no `loop`.** Every loop walks something with an upper bound, so it stops. `for` is a statement only.
- Assignment `x = …;`, `x += …;`, `x -= …;`, `x *= …;`. The left side is a single variable. There is one more form, `xs[i] = …;`, which changes one member of a buffer (see below).
- `if … { } else if … { } else { }`, `match value { pattern if cond => value, … }` and `{ … }` are expressions; the last expression in a block without a semicolon is the block's value. At the start of a statement they stand alone and need no semicolon.
- `return value`, `return`, `break`, `continue`.
- There are three kinds of call: the standard library's `name::name(args)` and `value.method(args)`, and `name(args)` for a function defined in the file or brought in from a module. Standard-library arguments may be named (`max: 256K`); arguments to your own functions and to imported ones are positional and unnamed. No closures, no function values; functions and variables have separate names that do not interfere.
- Tuples `(a, b)`, `()`. Members are taken out by pattern only (`let (a, b) = …;`); there is no `.0`.
- Types of your own (S23): `Group { name: n, gid: 0, members: "" }` makes a value of a `struct`, with every member written, in the order of the definition, as `name: value`; `group.name` takes a member. `Line::Entry(group)` and `Line::Blank` make a value of an `enum`, and a variant always has the name of its type in front. A value never changes once made: there is no `group.gid = …`.
- Arrays: `[a, b, c]` written out, or collected from a sequence (`.collect(max: N)`); `xs[i]` takes the `i`-th member, counting from 0, and `xs` can only be a variable. Whether an index can go out of range is checked by the checker (4.3), and a program for which it cannot tell does not pass. An array never changes once made: there is no `xs[i] = …`; that is how a buffer is written.
- Buffers (S24, only in probes): `let mut xs: [Int; max 4096] = [];` declares an empty one, with the type written out and nothing but `[]` after the equals sign; `xs.push(value);` adds one at the end and `xs[i] = value;` changes one that is already there, and these two are statements that hand back no value; `xs[i]` takes one and `xs.len()` is how many there are now. Whether it is full when something is added, and whether an index is among the members already put in, is checked by the checker as well (4.1, 4.3).
- Lending a buffer (S26, only in probes): a function writes its parameter as `out: &mut [Byte; max 4K]` and the call is `f(&mut out)`; written after the texts a probe takes, such a parameter is a buffer supplied from outside for the probe to write into. `&mut` can be written in these two places only (4.1, 4.7).
- Looking at text byte by byte: `text[i]` is the `i`-th byte of `text`, an integer from 0 to 255, and `text` can only be an immutable variable; `text.len()` is how many bytes it has; `text.substr(start, count)` cuts a piece out. Whether an index can go out of range is checked in the same way (4.1, 4.3).

Operator precedence, lowest first, same as Rust:

| Level | Operators | Note |
|---|---|---|
| 1 | `\|\|` | |
| 2 | `&&` | |
| 3 | `==` `!=` `<` `<=` `>` `>=` | Cannot be chained: `a < b < c` is an error |
| 4 | `\|` | |
| 5 | `&` | |
| 6 | `+` `-` | |
| 7 | `*` `/` `%` | |
| 8 | unary `!` `-` | |
| 9 | `.method()` `.field` `call()` | |

So `mode & 0o002 != 0` is `(mode & 0o002) != 0`. In C the same line means something else, an old trap.

### 3.4 Patterns

`_`, a variable name, an integer (optionally negative), a string, `true` / `false`, a variant (`Ok(text)`, `None`, `Err(FsError::NotFound)`), a tuple, and alternatives joined with `|`. For types of your own (S23): `Line::Entry(group)`, `Group { name: n, gid: _, members: _ }`. The pattern of a `struct` has to mention every member (in any order), with `name: _` for the ones not needed; there is no `..`.

### 3.5 Literals

- Integers: `20_000`; `0o644`, `0xff`, `0b1010`; size suffixes `K` / `M` / `G` (times 1024, capitals only, only after a decimal number).
- **C-style octal such as `0644` is rejected**, with a hint to write `0o644`. File modes are everyday business in this language and this trap has to be closed.
- A number beyond the range of an unsigned 64-bit integer is rejected.
- Strings: double quotes, single line, escapes limited to `\n \r \t \0 \\ \" \u{hex}`.
- Bytes: `b'x'` is another way of writing an integer, the ASCII code of that character; `b':'` is 58. Between the quotes there is exactly one printable ASCII character or a space, and the escapes are limited to `\n \r \t \0 \\ \'`; any other byte is written as a number (`0x80`). It can stand wherever an integer can, patterns included, and has no type of its own.

### 3.6 Reserved words

`check fn use let mut if else for in match return break continue true false` are keywords (`fn` only at the top level of a file, `use` only at the very top). Another 36 words cannot be used today and are kept for later:

`struct enum impl trait type mod pub const static while loop unsafe extern as where requires ensures invariant decreases proof axiom ghost linear move ref self Self super crate dyn async await yield try macro effect`

So a v0 program dropped into the full language later will not break on a new keyword. Two of them are in use already: `requires` and `ensures` can be written after the return type of a function, and nowhere else. `decreases` is in use too (S25): written after those two, it says which parameter goes down in a function that calls itself (4.1); the `calls` that follows it is not reserved and can still be a name anywhere else. `axiom` is in use as well (S16): only at the top level of a file and directly followed by `fn` (4.9), and still an unusable word anywhere else. `struct` and `enum` are in use too (S23): only at the top level of a file, where they define a type (4.1); `impl` and `trait` are still kept, since types have no methods. `linear` is still kept and unused: S18 brought values that are used exactly once (receipts, 4.8), but which types are like that is fixed by the language, so a program has no use for the word.

### 3.7 Grammar

```ebnf
file    = { use } { item } ( check | probe | fix ) { item } ;
item    = fn | axiom | struct | enum ;
module  = { use } ( fn | struct | enum ) { fn | struct | enum } ;
use     = "use" name "::" ( import | "{" import { "," import } "}" ) ";" ;
import  = name | Name ;
struct  = "struct" Name "{" member { "," member } "}" ;
member  = name ":" type ;
enum    = "enum" Name "{" variant { "," variant } "}" ;
variant = Name [ "(" type { "," type } ")" ] ;
check   = "check" name "(" ")" "->" type { clause } block ;
probe   = "probe" name "(" param { "," param } ")" "->" type { clause } block ;
fix     = "fix" name "(" ")" "->" type { clause } block ;
param   = name ":" ( "Str" "max" int | lent ) ;
lent    = "&" "mut" "[" type ";" "max" int "]" ;
fn      = "fn" name [ "<" tparam { "," tparam } ">" ] "(" [ fparam { "," fparam } ] ")" "->" type
          [ "requires" expr ] [ "ensures" expr ] [ "decreases" name "calls" int "else" expr ] block ;
tparam  = Letter [ ":" "Eq" ] ;
axiom   = "axiom" "fn" name "(" [ fparam { "," fparam } ] ")" "->" type [ "max" int ]
          [ "requires" expr ] [ "ensures" expr ] "budget" "steps" int ";" ;
fparam  = name ":" ( type [ "max" int ] | lent ) ;

clause  = ( "reads" | "stats" | "tightens" | "demotes" ) string { "," string }
        | "sees" ( "ports" | "procs" ) { "," ( "ports" | "procs" ) }
        | "budget" limit { "," limit }
        | "total" ;
limit   = ( "steps" | "bytes" ) int ;

type    = Name [ "<" type { "," type } ">" ]
        | "(" [ type { "," type } ] ")"
        | "[" type ";" "max" int "]" ;

block   = "{" { stmt } [ expr ] "}" ;
stmt    = "let" [ "mut" ] pattern [ ":" type ] "=" expr [ "else" block ] ";"
        | "for" pattern "in" expr [ ".." expr ] block
        | name ( "=" | "+=" | "-=" | "*=" ) expr ";"
        | name "[" expr "]" "=" expr ";"
        | expr ";"
        | if | match | block
        | ";" ;

expr    = or ;
or      = and    { "||" and } ;
and     = cmp    { "&&" cmp } ;
cmp     = bitor  [ ( "==" | "!=" | "<" | "<=" | ">" | ">=" ) bitor ] ;
bitor   = bitand { "|" bitand } ;
bitand  = sum    { "&" sum } ;
sum     = term   { ( "+" | "-" ) term } ;
term    = unary  { ( "*" | "/" | "%" ) unary } ;
unary   = ( "!" | "-" ) unary | postfix ;
postfix = primary { "." name [ "(" args ")" ] | "[" expr "]" } ;
primary = int | string | "true" | "false"
        | path [ "(" args ")" ]
        | Name "{" name ":" expr { "," name ":" expr } "}"
        | "(" [ expr { "," expr } ] ")"
        | "[" [ expr { "," expr } ] "]"
        | block | if | match
        | "return" [ expr ] | "break" | "continue" ;
args    = [ arg { "," arg } ] ;
arg     = [ name ":" ] ( expr | "&" "mut" name ) ;
path    = ident { "::" ident } ;

if      = "if" expr block [ "else" ( if | block ) ] ;
match   = "match" expr "{" arm { arm } "}" ;
arm     = pattern [ "if" expr ] "=>" ( ( if | match | block ) [ "," ] | expr "," ) ;

pattern = pat { "|" pat } ;
pat     = "_" | name | [ "-" ] int | string | "true" | "false"
        | Path [ "(" pattern { "," pattern } ")" ]
        | Name "{" name ":" pattern { "," name ":" pattern } "}"
        | "(" [ pattern { "," pattern } ] ")" ;
```

`name` starts with a lowercase letter or underscore; `Name` / `Path` start with a capital. A trailing comma is allowed wherever items are comma-separated, with one exception: a single item in parentheses. `(x)` is just `x`, and `(x,)` is rejected (there are no one-element tuples). The comma after the last arm of a `match` may be omitted. An arm that starts with `if`, `match` or `{` ends at its own `}`; its comma may be omitted too, and no operator may follow it (the same rule as for statements, and the same as Rust). As far as the grammar goes an index can follow any expression; what it may follow is for the type layer to say (only a variable holding an array or a text, 4.1). As far as the grammar goes a `[]` with no members can be written anywhere; only where a buffer is declared is it not rejected (S24, 4.1). `name[index] = value;` changes one member of a buffer; the left side can only look like this, and only `=` can be used. `xs.push(value);` is, to the grammar, just an `expr ";"`. `int` includes a byte written `b'x'` (3.5): the lexer has already turned it into an integer, so the grammar does not mention it. `lent` is a borrowed buffer (S26): among the parameters of a probe it has to come after the texts, which is for the type layer to say; the grammar also allows it on an axiom, where it is rejected. `probe`, `fix` and `max` are not reserved; they mean something special only in the positions above, and `tightens` and `demotes` are like the other words of a contract. Neither is `result`, which means "the value handed back" only after `ensures`. What follows `requires` or `ensures` is, as far as the grammar goes, an expression; what it may look like is for the type layer to say (4.1). `file` is a program and `module` is a module; which one a file is depends on whether it has a `check` (or a `probe`, or a `fix`). As far as the grammar goes `tightens` can be written on any kind of program; only on a `fix` is it not rejected. A module name in a `use` cannot contain capital letters (some file systems do not tell upper case from lower), and of the names brought in, those that start with a lowercase letter are functions and those that start with a capital are types (S23). Whether `Name { …` makes a value of a `struct` is settled by looking three tokens ahead (`{`, a name, then `:` or `,`), so the `{` in `if x == None { … }` is still the block of the `if`. The name of a type has at least two letters; a file that holds only types is a module too. `Letter` is a single capital letter, a type parameter of a function (S16); inside a type it is written like any other `Name` and means something only in the function that declared it. As far as the grammar goes `axiom` can be written in any kind of program; only in the file of a probe is it not rejected.

### 3.8 Diagnostics

The reader of a diagnostic is usually a model: the forge hands it back verbatim for a rewrite. So:

- Every diagnostic has a line and column (columns count characters; a CJK character is one column) and an explanation, with a fix when one can be given. They are written in Chinese.
- **Only the first error is reported.** One accurate error is worth more than a cascade.
- Common slips have their own messages: full-width punctuation, single-quoted strings, `0644`, `256k`, `=` in a condition, `while`, an empty array, assigning to a member of an array, a variant written in lowercase, a variant without the name of its type in front, shorthand or `..` when making a value of a `struct`, an `impl` for a type.

```
错误：阶段一没有 `while` 循环
  --> while_loop.wye:3:5
   |
 3 |     while true {
   |     ^^^^^
   = 提示：每个循环都要有上界，几丁才能算出它一定会停。用 for：for line in text.lines() { … } 或 for i in 0..10 { … }
```

("Error: stage one has no `while` loop. Hint: every loop needs an upper bound so that Chitin can work out that it stops. Use for: …")

## 4. Types, permissions, termination, budget

The rules in 4.1–4.4 are checked once by the front end (`wye-types`, `wye-perms`, `wye-bounds`) and once more on the node by Chitin (`chitin`), with separately written code.

### 4.1 Types (implemented)

**These are all the built-in types.** Besides them a program can define data types of its own (S23, see "Types of your own" below).

| Type | Notes |
|---|---|
| `Int` | The only integer type: 64-bit signed. A literal out of range is rejected |
| `Bool`, `Str` | No character type. `Str` cannot be concatenated. For going through one byte by byte see "Looking at text byte by byte" below |
| `Option<T>`, `Result<T, E>` | Variants `Some` `None` `Ok` `Err` |
| `Seq<T>` | A sequence of values. It can only be walked with `for`, indexed with `.nth(n)`, or collected into an array with `.collect(max: N)`. A program cannot build a new `Seq` |
| `[T; max N]` | An array: at most N values of type `T`, N from 1 to 256. See "Arrays" below. In a `let mut` variable it is a buffer (S24): empty to begin with, can be appended to, N up to 1,048,576, only in probes. See "Buffers" below |
| `Byte` | One byte (S26). Not a value, only a member of a buffer: what goes in and what comes out is an `Int` from 0 to 255. See "Lending a buffer" below |
| `(A, B, …)` | Tuple of 2 to 8 members. `(T)` is `T`; `()` is "no value" |
| `Finding` | The conclusion of a check. Produced only by `Finding::pass()` / `hit("…")` / `skipped("…")` |
| `Outcome` | The conclusion of a fix (S15). Produced only by `Outcome::done(receipt, "…")` / `reverted(receipt, "…")` / `nothing("…")` / `failed("…")`, usable only in a `fix` (4.8) |
| `Change` | A receipt (S18): one change a fix has really made. Obtained only from `fs::tighten` and `fs::demote`, exists only in a `fix`, and is accounted for exactly once on every path (4.8) |
| `FsError` | `NotFound` `Denied` `TooBig` `NotFile` `Other` |
| `Listener`, `Proc` | One row of the listener table / the process table |

**Rules** (each is pinned by negative cases in `crates/wye-types/tests/bad/`):

- **Only what is in the standard library can be called** (the table in 4.5 is all of it), **and functions defined in the same file** (a probe also has the axioms it states, 4.9). Those functions can themselves call only these two things, so "outside the standard library" still means "does not exist": `net::post(…)`, `fs::write(…)`, `sys::exec(…)` are rejected at this layer, with a message that checks cannot use the network / change files / run commands. Writing them inside a function changes nothing. There is no `unwrap`.
- **A computed value cannot be dropped silently.** A statement whose value is not `()` is an error. `fs::read(…);` does not pass: the `Result` must be handled. If you really do not want it, write `let _ = …;`.
- **A variable that receives a value must be used.** A variable that is never read is an error; one that is only assigned and never read is an error too (`n += 1` does not count as a read).
- **Types must match, with no implicit conversion.** The condition of `if` must be `Bool` (a number will not do). Both sides of `==` `!=` have the same type, and only `Int`, `Str` and `Bool` can be compared. `<` `<=` `>` `>=`, arithmetic and bit operators take `Int` only. `&&` `||` `!` take `Bool` only.
- **`match` must be exhaustive.** The diagnostic names the missing case (`missing Err(_)`). The same goes for an `enum` of your own (S23). An arm with an `if` guard does not count. A pattern too complex to finish checking (there is a step limit) is rejected instead of being computed forever.
- **The pattern of a `let` must always match**, or it needs an `else`. The `else` must leave (`return` / `break` / `continue`). If the pattern always matches, an `else` is not allowed.
- **A check must reach a conclusion.** Every path either ends in a `Finding` or has returned one. The return type can only be `Finding`. The same goes for a fix, which gives an `Outcome`; the two kinds of conclusion do not mix, and neither is data: they cannot be parameters or return values of functions, or members of arrays.
- **Only a fix can act** (S15): `fs::tighten`, `fs::demote` and `Outcome::…` written in a check, a probe or their functions are rejected. Other names that would change things (`fs::write`, `fs::chmod`, …) do not exist in a fix either.
- **Receipts and conclusions are used exactly once** (S18, 4.8): a `Change` (a receipt) and an `Outcome`, and the values that may hold a receipt (`Option<Change>`, `Result<Option<Change>, FsError>`), have to be accounted for exactly once on every path: not dropped (not with `_` either), not used twice, and accounted for alike on the paths of a branch. They can be kept only in immutable variables in the body of a `fix`: not in functions, not in tuples or arrays, not in mutable variables. Every other value can be used as often as one likes, as before.
- **Unreachable code is an error.** Nothing may follow `return`, `break` or `continue`.
- Only variables declared with `let mut` can be assigned, and the type does not change. `+=` `-=` `*=` are for `Int` only. `variable[index] = value;` can only change a member of a buffer (S24). `break` / `continue` only inside `for`.
- **Types have a size limit.** A type has at most 256 parts (`Option<(Str, Int)>` has 4) and at most 64 levels. Without a limit, each line of `let b = (a, a, a, a, a, a, a, a);` makes the type eight times larger, and ten lines exhaust the checker's memory (found and fixed during the budget work; see the end).
- `None`, `Ok(…)` and `Err(…)` on their own do not show their full type and need context (`let best: Option<Int> = None;`). **There are no unknowns in type checking.** A type is either computed from the inside out or carried in from an outer annotation; if neither is available, it is an error asking for an annotation. This is deliberate: Chitin only checks and does not infer, so the front end must not depend on inference either.

**Functions** exist only to avoid copying the same code several times. A function is pure: data in, data out. It cannot touch the system and cannot produce a finding.

```rust
// The n-th field (from 0) of a line separated by spaces or tabs; a run of white space counts as one.
fn field(line: Str, n: Int) -> Option<Str> {
    let mut at = 0;
    for chunk in line.split(" ") {
        for word in chunk.split("\t") {
            if word.is_empty() {
                continue;
            }
            if at == n {
                return Some(word);
            }
            at += 1;
        }
    }
    None
}
```

- **Data in, data out.** 0 to 8 parameters, each with its type written. Parameters and the result can only be `Int`, `Bool`, `Str`, and `Option`, `Result`, tuples and types of your own (S23) built from them. A sequence (`Seq`) can be neither passed in nor returned: pass the text and cut it inside the function. A `Finding` cannot be returned: only the `check` itself reaches a conclusion. Returning nothing (`()`) is not allowed either: a function cannot touch the system, so one that returns nothing does nothing.
- **A function cannot touch the system or produce a finding** (4.2). Reading files and looking at ports and processes are written in the `check`, and what was read is passed in as an argument.
- **No unbounded recursion.** How deep a recursion goes cannot be said in advance, so neither termination nor the worst-case step count could be computed. A function in a probe may call itself, provided its header states how deep at most and how many times at most (S25, see "Functions that call themselves" below); in a check or a fix it may not, write a `for`. Coming back to itself through other functions (two functions calling each other) is not allowed anywhere.
- Parameters cannot be modified and must be used. The body follows the same rules as the body of a `check`; it must end with a value of the declared type, and `return value` can hand it over early.
- A function that is defined must be called somewhere. Functions cannot share a name with each other or with the `check`. A file has at most 32 functions.
- **With every call expanded, the program must not be too large**: at most 1,048,576 expressions and at most 256 levels of nesting (the same number as the package's nesting limit). The later layers recompute a function's body at every call with the arguments of that call; without this limit, thirty functions that each call the previous one twice would make the checker do a billion computations from a few dozen lines. The rule is in `wye-core/src/expand.rs`, and the front end and Chitin use the same code.

**Contracts on functions.** A function like the one above has no account of its own: every call walks its body again with the arguments of that call (4.4). Give a function a contract and it is **checked once, by itself**, and the places that call it look only at the contract:

```rust
fn field(line: Str max 32K, n: Int) -> Option<Str>
    requires n >= 0 && n <= 8
{ … }

fn days(line: Str max 32K) -> Int
    ensures result >= -1 && result <= 99999
{ … }

fn between(n: Int, lo: Int, hi: Int) -> Int
    requires lo <= hi
    ensures result >= lo && result <= hi
{ … }
```

| Written as | Meaning | Checked where |
|---|---|---|
| `max N` on a parameter | The text in this parameter is at most N bytes (1 to 1M) | At the call: rejected if the text given may be longer |
| `requires condition` | The range an integer parameter must be in; how parameters relate to each other | At the call: rejected if the number given may be outside, or if the relation cannot be shown to hold |
| `ensures condition` | The range the number handed back is in; how it relates to the parameters | In the function: at every place a value is handed back, rejected if it may be outside, or if the relation cannot be shown to hold |

- A function with any one of the three has a contract. In a function with a contract, **every parameter that holds text must have a `max`** (`Str`, and an `Option`, `Result` or tuple with a `Str` inside); a parameter with no text in it may not have one.
- `requires` is a list of comparisons (`<` `<=` `>` `>=` `==`) joined by `&&`. Each side of a comparison is a linear expression: `Int` parameters and numbers put together with `+`, `-`, negation and "times a number". No "or", no `!=`, no function calls, no product of two parameters.
  - A comparison that mentions one parameter (`n >= 0`, `2 * n <= 64`) is that parameter's **range**. Conditions on one parameter that cannot hold together (`n > 9 && n < 3`), a condition that limits nothing and a condition that can never hold are all rejected. An integer parameter that is not mentioned can be any number.
  - A comparison that mentions two or more parameters (`lo <= hi`, `hi - lo <= 4096`, `a + 1 < 2 * b`) is a **relation**. `==` counts as two. At most 16.
  - A comparison that mentions no parameter at all (`1 < 2`) is rejected.
- `ensures` is written the same way, with one more name, `result` (the value handed back); for now it can only be written on a function that returns `Int`. **Every comparison must mention `result`**: one that mentions only `result` is its range, and one that also mentions parameters (`result >= lo`, `result == a + b`) is a relation between the result and the parameters, again at most 16. A comparison that speaks only of parameters is a requirement on them and belongs in `requires`. A function with `ensures` cannot have a parameter named `result`.
- `requires` first, `ensures` second, each at most once.
- **A contract is not taken on trust; it is checked.** The range written in `ensures` has to contain the range computed from `max` and `requires` (4.4): wider is fine, narrower is rejected. Callers use the computed range, not the written one. Relations are checked in the same spirit (4.3): for one in `requires`, every call must show that the arguments given there meet it; for one in `ensures`, every place in the function that hands back a value (the final value and every `return`) must show that it is met. Only because of that may the body treat the relations in `requires` as known, and a caller treat the relations in `ensures` as known.
- Functions with and without contracts may call each other, and functions in a module may have contracts. The other rules (pure, no unbounded recursion, must be called) are unchanged.
- A contract is used only while checking. Nothing is checked at run time: the interpreter takes the same path as without the contract and spends the same steps.

This buys three things:

- **The work of checking no longer grows with the number of calls.** When the "size with every call expanded" is computed, a call to a function with a contract counts as one expression (depth still adds up: execution does walk into it). Thirty functions each calling the previous one twice: without contracts that is four billion expressions when expanded and is rejected at this layer; with contracts it is a few dozen. There is one more limit: the main body plus each function with a contract, each expanded on its own, must add up to no more than 1,048,576 expressions; a function without a contract called from inside one with a contract is still expanded.
- **The functions of a module can be checked on their own.** Without waiting for a caller, it is known how many steps one call costs at most.
- **A fault is reported where it has to be fixed.** Arguments that do not meet the contract are reported on the line of the call; something that does not work out inside the function is reported inside the function, with a note that it was checked by itself and without regard to what any caller hands it.

**Functions that call themselves** (S25, probes only). An expression inside parentheses is an expression again, and below a tree there is a tree: such things nest, how many levels is not known in advance, and a `for` has to manage a stack of its own to follow them. Letting a function call itself is far more direct, on the condition that two numbers are written in its header, **how deep at most** and **how many times at most**:

```rust
// An expression in prefix form: the operator comes first and a number is one digit. `+1*23` is 1 + 2 * 3.
// Read one starting at byte `at`; hand back (its value, the byte before which reading stopped).
fn value(text: Str max 64, at: Int, depth: Int) -> Option<(Int, Int)>
    requires at >= 0 && at <= 64 && depth >= 0 && depth <= 16
    decreases depth                        // depth goes down by at least 1 every time it calls itself
    calls 64 else None                     // one call from outside runs the body at most 64 times; after that, None
{
    if depth <= 0 || at >= text.len() {
        return None;
    }
    let c = text[at];
    if c >= b'0' && c <= b'9' {
        return Some((c - b'0', at + 1));
    }
    let Some((left, next)) = value(text, at + 1, depth - 1) else {
        return None;
    };
    if next < 0 || next > 64 || left < 0 || left > 1000 {
        return None;                       // a number from a call to itself is only known to be an Int: compare before use
    }
    …
}
```

- **`decreases p`: how deep at most.** `p` is an `Int` parameter of this function, with both ends given in `requires`, between 0 and 64. At every call to itself in the body, that position must be written `p - number` (the number at least 1). It is not that the value is computed and seen to be smaller; it is written that way, and Chitin checks it at a glance. The result may not fall below the lower end in `requires`: that is checked by range, as at any call, so there is always an `if depth <= 0 { return …; }` before the call (`== 0` will not do: `!=` does not narrow a range). Since every level takes off at least 1 and cannot pass the lower end, the number of levels is bounded: the difference of the two ends in `requires`, plus one.
- **`calls N else value`: how many times at most.** Depth alone gives no step count: calling itself twice at each level makes 2 to the power 64 at 64 levels. So there is also a counter that is not visible: a call from outside the function sets it to N (1 to 1,048,576), and every run of the body takes 1 off. Called again at 0, the body is not run and the value after `else` is handed back. That value has to be a constant (a number, a text, `true`, `None`, `Err(MyError::TooLong)`, and tuples and types of your own made of these) and has to keep `ensures`. Running out is not a failure, and the probe still has a result: what to hand back then is something the author writes here.
- **Both are required**, and writing them on a function that does not call itself is rejected. Both come after `requires` and `ensures`, `decreases` first and `calls` second. Such a function always has a contract, so every parameter with text in it needs its `max`.
- **What a call to itself hands back is known by its type alone.** A number can be anything (within what `ensures` says, if there is one), and a text is as long as "the longest text in the program". So a position it hands back has to be compared again on the spot before it is used as an index, and a number before it is computed with, as with what comes out of a buffer. The same goes for a call from outside: with no `ensures`, the number can be anything.
- **Only calling itself.** Two functions that call each other are still rejected; make them one function with one more parameter that says which job it is doing. A generic function cannot call itself. A program can have several such functions, and one can call another as long as it does not come back round; each call from outside sets that function's own counter afresh.
- **Only in probes.** In a check or a fix it is rejected, it cannot be written in the package format, and Chitin rejects one it finds there as well: nothing changed on the nodes. A module may hold such a function; only a probe can import it.
- For how steps are computed see 4.4, for the stack 4.10. `examples/probes/calc.wye` is a complete one: expressions with parentheses, multiplication and division first, at most 64 levels deep.

**Generic functions** (S16). "Use it if there is one, otherwise use the other" takes one function for text and another for numbers, with bodies that are the same to the letter. Write type parameters after the function's name and it is written once:

```rust
// Use it if there is one, otherwise use the other. T stands for some kind of data.
fn or<T>(found: Option<T>, fallback: T) -> T {
    match found {
        Some(value) => value,
        None => fallback,
    }
}
```

In `or(value_of(line, "ENCRYPT_METHOD"), method)` `T` is `Str`; in `or(number_of(line, "PASS_MIN_DAYS"), min_days)` it is `Int` (`examples/18`).

- **A type parameter is one capital letter**, written in angle brackets after the function's name, at most 4: `fn first<A, B>(…)`. The only bound is `T: Eq` (below), and there are no defaults. A `check`, a `probe`, a `fix` and an axiom (4.9) take no type parameters themselves.
- **Nothing is written at the call** (there is no `or::<Int>(…)`). Which type `T` is is read off the arguments given, left to right, so every type parameter has to appear in the type of some parameter. It is read in that one direction only and never guessed backwards: an argument that is a `None` of no visible type still needs an annotation first.
- **A type parameter can only be data**: `Int`, `Bool`, `Str`, and `Option`, `Result`, tuples and types of your own (S23) built from them, which is what a function's parameters could hold all along. Not a `Finding`, not a sequence, not an array.
- **The body is checked twice.** Once against the definition: `T` is just `T` and could be any of those, so such a value can only be passed along as it is: bound to a variable, handed back, put into an `Option` or a tuple. It cannot be computed with, compared (one with `: Eq` can be compared for equality, see below), given a method call or matched against a literal, and one cannot be made from nothing. Passing this round means the body makes sense for every type. Then once for each type it is actually used at (below: "an instance"): `T` is replaced by that type and the body is checked again from the start under the ordinary rules.
- **After that there are no type parameters left in the program.** The function table of the core representation holds `or<Str>` and `or<Int>`, two ordinary functions, placed where the definition stands, the one used first coming first. The package is **byte for byte** the one you get from writing two functions `or_text` and `or_number` by hand. Everything from here on (permissions, budget, the package, Chitin, the interpreter) sees the program with the instances made. Among the types Chitin knows there is no "type parameter", and the package format cannot write one. So generics changed nothing in the core representation, the package, Chitin or the interpreter; nodes need no upgrade, and nothing was added to what has to be trusted (as with modules).
- **Each type a function is used at counts as one function.** With the instances made, and counting imported functions, the limit is still 32. All generic functions together may make at most 256 instances, which is enforced while they are being made.
- **No recursion**, not even with `decreases` (S25). This is checked before any instance is made: a generic function that goes round in a circle could grow its type by a level on every turn, and the instances would never end.
- **It can have a contract.** `requires` and `ensures` as before. A parameter whose type is a type parameter may have a `max` (`x: T max 1K`): it counts in an instance where `T` is text and is ignored in one where it is not. In a generic function with a contract, an instance that holds text where a `max` should have been written is rejected, and the diagnostic names the call that used it at a text type.
- **It can live in a module**, and is imported and called like any other function.

**There is one bound: `T: Eq`** (S17). "There is a value, and it is exactly the one wanted" has to compare two `T`s, which a type parameter without a bound cannot do. Write `: Eq` after the type parameter:

```rust
// There is a value, and it is exactly the one wanted.
fn is<T: Eq>(found: Option<T>, wanted: T) -> Bool {
    match found {
        Some(value) => value == wanted,
        None => false,
    }
}
```

- **With `Eq`, values of that type can be compared with `==` and `!=`.** Everything else stays: no ordering, no arithmetic, no method calls, no taking apart. Something that holds it, `Option<T>` or `(T, T)`, cannot be compared as a whole and has to be taken apart first, as everywhere else.
- **A call can only give `Int`, `Str` or `Bool`**, the three types `==` could compare all along. Anything else (`Option<Int>`, a tuple, a type of your own) is rejected on the line of the call, at the argument that settles `T`. A generic function that hands its own type parameter to one marked `Eq` needs `Eq` on its own; that is rejected when the definition is checked, not when it is used.
- **Written means used.** A type parameter marked `Eq` whose values the function never compares (and never hands to another parameter marked `Eq`) is rejected: a bound that is not needed only narrows what a call may give.
- **There are no other bounds.** No traits, no way of defining a bound, one per type parameter; `T: Ord` is rejected with a message that `Eq` is the only one. Only `Int` can be ordered, and that needs no type parameter.
- **The bound, too, exists only before type checking.** In each instance what is compared is two values of that one type: in `is<Str>` two pieces of text, scanned by length and charged by the price list (4.4); in `is<Int>` two numbers. The package is byte for byte the one you get from writing `is_text` and `is_number` by hand. Chitin, the package and the nodes never learn there was a bound.

**Modules** put functions in another file, so that several checks can share them instead of each carrying a copy. Since S23 types can live in modules as well; the rules for that are under "Types of your own" below.

```rust
// text.wye: only functions, so it is the module text  // a check that uses it
fn field(line: Str, n: Int) -> Option<Str> { … }        use text::{field};
fn has_option(options: Str, name: Str) -> Bool { … }    check tmp_mount_options() -> Finding … {
                                                            … field(line, 1) …
                                                        }
```

**Modules exist only on the side where programs are written.** During type checking, the functions a program uses (and the ones those call, all the way down) are linked into the function table of the core representation; the ones it does not use are left out. From there on (permissions, budget, the package, Chitin, the interpreter) what is seen is **the same program** as if those functions had been written in the program's own file: `examples/modules/tmp_mount_options.wye` and `examples/14_tmp_mount_options.wye` produce packages that are identical byte for byte. So modules changed nothing in the core representation, the package, Chitin or the interpreter; nodes need no upgrade, and there is nothing more to trust.

- **A file sees only the functions it defines and the ones it brings in with `use`.** A function in a module cannot see anything in the file that imports it, nor anything in another module that its own file did not import. Two files may each have a function of the same name without conflict.
- **What is brought in must be a function defined in that module**: a module cannot pass on what it imported itself. **What is brought in must be called**: someone reading a program sees in its `use` lines exactly what is really used. An imported function cannot share a name with a function defined in the file or with the `check`; of two functions with the same name in two modules only one can be brought in (there is no renaming).
- A module cannot be named after part of the standard library (`fs`, `host`). There is no call of the form `text::field(…)` with the module name in front: import first, then call by name.
- Modules may import each other. Functions still cannot call in a circle, and that is caught across files too.
- **Every function of a module that is read in must pass**, whether or not this program uses it: if the module is broken, a program that uses it is not good. The functions of a module are not required to be called.
- Limits: a program may mention at most 16 modules (the ones its modules import count too); each file has at most 32 functions and 64 KB; **once linked, a program has at most 32 functions**, its own and the ones brought along counted together.
- Where nobody has said how to find modules, none are available (the library entry point `check_source` is such a place); a `use` is rejected there with the advice to write the functions in the file itself.
- A diagnostic points at the line of the file where things go wrong. When the fault is inside an imported function and was found while computing one particular call, it also says which call in the program that was (in `--json`, a fault inside a module carries an extra `file` entry).
- `wye check` on a module checks syntax, types and permissions. For a function without a contract that is all: how many steps it costs depends on what its caller hands it (4.4). A function with a contract is checked there and then, and the steps one call costs at most are printed, computed for the worst case its `max` and `requires` allow. A module itself has no budget.

**An array** is a group of values with a bounded count that can be taken by position. A sequence of cut pieces (`Seq`) can only be walked from the start; to look at the third piece and the seventh together, collect it into an array first.

```rust
let Some(parts) = line.split(":").collect(max: 7) else {
    return Finding::hit("a line has more than seven fields");
};
if parts.len() < 7 {
    return Finding::hit("a line has fewer than seven fields");
}
let shell = parts[6];          // here parts has exactly 7 members, so index 6 is inside
```

- **Two origins.** Written out: `[22, 80, 443]`, 1 to 256 members, all of one type; its type is `[Int; max 3]`, the `max` being the number written. Collected from a sequence: `seq.collect(max: N)` with N a literal number (1 to 256) gives `Option<[T; max N]>`. **A sequence with more than N items gives `None`, never a part of it**: if only the first N were kept silently, "no problem found" could be false.
- **`max` is part of the type.** `[Str; max 4]` and `[Str; max 8]` are two types, and the two branches of an `if` giving one each do not match.
- **Members can only be data**: `Int`, `Bool`, `Str`, and `Option`, `Result`, tuples and types of your own (S23) built from them. No arrays inside arrays; rows of the listener and process tables and `Finding` cannot go in (to look at ports by position, walk the table with `for`).
- **Three things can be done with one**: `xs.len()` is the number of members, `xs[i]` takes the `i`-th (`i` an `Int`, counting from 0), and `for x in xs { … }` walks them. Only a variable can stand before an index: `"a:b".split(":")[0]` and `f()[0]` are rejected; put the array in a `let` first.
- **Whether an index is in range is checked, not discovered at run time.** If it cannot be shown that `i` is at least 0 and less than `xs.len()`, the program is rejected (4.3). So `xs[i]` hands back the member itself, not an `Option`, and there is no "out of range" branch to write.
- **An array never changes once made.** No `xs[i] = …`, no appending. What can be appended to one by one, and changed after it is in, is a buffer (S24, below): an array declared as `let mut name: [T; max N] = [];`, the only such declaration. No other array can go into a `let mut` variable, and neither can one inside a tuple or an `Option`.
- **Arrays do not go into functions.** Neither the parameters nor the result of a function, nor the result of a probe, can be an array or contain one: a function's contract cannot yet say how long an array is. Pass the members one by one.
- Two arrays cannot be compared with `==`, and there is no pattern that takes an array apart.
- The memory an array takes counts toward `budget bytes` (4.4).

**Looking at text byte by byte.** Some things cannot be done by cutting at a separator (`lines`, `split`): a space inside quotes is not a separator, a quote after a backslash is not a quote, a name may or may not contain a control character. Those need the text one byte at a time. There is no separate byte-string type; three things were added to `Str`:

```rust
if name.len() > 32 {
    return Finding::hit("a user name is longer than 32 bytes");
}
for i in 0..name.len() {
    if name[i] < b' ' || name[i] > b'~' {       // i is in 0..name.len(): the index is inside
        return Finding::hit("a user name contains a control character or a non-ASCII one");
    }
}
```

- **`text.len()`** is the number of **bytes**, not of characters: `"一二".len()` is 6. Any expression that gives a text can stand before it.
- **`text[i]`** is the `i`-th byte, an `Int` from 0 to 255, counting from 0. **`text` can only be an immutable variable**: `line.trim()[0]` and `"abc"[0]` are rejected, put the text in a `let` first; a `let mut` text variable will not do either, since the text in it can be replaced and "`i` is less than its length" would not stay true.
- **`text.substr(start, count)`** is the `count` bytes starting at byte `start`, as an `Option<Str>`. If either number is negative, if the piece reaches beyond the text, or **if either end falls inside a character**, it is `None`. So what is cut out is still a whole text: half a character cannot be made in this language. Any expression that gives a text can stand before it.
- **Whether an index is in range is checked**, as with arrays (4.3): if it cannot be shown that `i` is at least 0 and less than `text.len()`, the program is rejected. So `text[i]` hands back the number itself, not an `Option`.
- There is no character type. `b'a'` is another way of writing the integer 97 (3.5); a non-ASCII character takes several bytes and has to be compared byte by byte, or cut out and compared as a text.
- A text still cannot be changed or concatenated. A buffer (S24, below) can hold pieces cut from texts one after another; to put new content together, write into a buffer of bytes (S26), and what comes out is bytes, not a `Str`.

**Types of your own** (S23). A line of a configuration file, taken apart, is "a name, a number, a list of members"; a line may be "blank, unreadable, or a group". Tuples and `Option` can say that too, but the reader has to remember which position is which and what exactly `None` stands for. A program can give these things names:

```rust
// One line of /etc/group: name:password:GID:member,member,…
struct Group {
    name: Str,
    gid: Int,
    members: Str,
}

// What a line is: blank or a comment; unreadable; a group.
enum Line {
    Blank,
    Broken,
    Entry(Group),
}

match parse(line) {                     // parse is a function of the program; it hands back a Line
    Line::Blank => {}
    Line::Broken => {
        return Finding::skipped("/etc/group 里有看不懂的行，没有查");
    }
    Line::Entry(group) => {
        if group.gid == 0 && !group.members.is_empty() {
            return Finding::hit("GID 是 0 的组里有成员");
        }
    }
}
```

(The whole program is `examples/21`.)

- **Two kinds.** A `struct` is a few named members side by side, 1 to 16 of them. An `enum` is one of several cases (variants), 1 to 64 of them; a case can carry 1 to 16 values, by position and without names, or none. An `enum` with a single case that carries nothing is rejected: it says nothing. Like functions they are written at the top level of the file, before or after the `check`. A file defines at most 32; once modules are linked in, a program uses at most 32 as well.
- **Data only.** A member can only be `Int`, `Bool`, `Str`, and `Option`, `Result`, tuples and other types of your own built from them. `Finding`, `Outcome`, receipts, sequences, arrays, `FsError` and rows of the listener and process tables cannot go in. So a conclusion cannot be carried around inside one, and a receipt cannot be hidden in one (the rules of 4.8 are untouched).
- **A type cannot contain itself.** Not directly, and not by way of an `Option`, a tuple or another type that leads back to it: how much room a value takes has to be settled when the type is defined. So linked lists and trees cannot be written; to hold a run of like things, use an array (the members of an array may be a type of your own). The limit on the size of a type stands as before (256 parts, 64 levels), and a type of your own counts with every member inside it.
- **Making a value.** `Group { name: name, gid: gid, members: members }`: every member is written, in the order of the definition, as `name: value`; there is no shorthand (`Group { name, … }`) and no `..`. `Line::Entry(group)`, `Line::Blank`: **a variant is always written with the name of its type in front.** So a variant can be called anything: it cannot be confused with the built-in `Ok` and `Some`, and two types with a variant of the same name do not collide.
- **Using a value.** `group.gid` takes a member; what stands in front can be any expression that gives such a value, and members can be taken in a row (`a.b.c`). In `match` and `let` a pattern takes it apart: `Line::Entry(group)`, `Group { name: n, gid: _, members: _ }`. The pattern of a `struct` has to mention every member, in any order, with `_` for the ones not needed. **A `match` on an `enum` of your own must be exhaustive too**, and the diagnostic names the missing case (`Line::Broken`).
- **A value never changes once made.** There is no `group.gid = 0`; to change one member, make a new value. One held in a `let mut` variable can be replaced whole.
- **No methods, no `impl`, no type parameters, no `==`.** To compare, compare members, or take the cases apart with `match`; a type parameter marked `Eq` does not accept one either.
- **Functions take them and hand them back**, and so do generic functions: the `T` in `or(found, fallback)` can be `Group`. In a function with a contract, a parameter with text inside still has to state `max` (`group: Group max 4K`, which speaks of every piece of text in it). A probe can hand one back (4.7). An axiom cannot (4.9): the code outside does not know a type this program defined.
- **Names.** An initial capital and at least two letters (a single capital letter is a type parameter); not a built-in name (`Option`, `Str`, `Finding`, `Some`, …); no two of a name in one file. **A type defined in the program file must be used.**
- **They can live in modules too**, and are brought in by the same `use` as functions: `use group::{Line, parse};`. Only the types whose names are *written* in the program need to be brought in: the piece above writes only `Line::…`, and `Group` comes along with `Line`; bringing it in without writing it is rejected. Two files that each define a type of the same name have two types, and they do not match; to share one, define it in one module and bring it in everywhere else. A file that holds only types is a module as well. There is no `group::Line` with the module name in front. The types of a module need not all be used; a broken one (mentioning a type that does not exist, containing itself) still fails the program that uses the module.
- **Names exist only on the side where programs are written.** The core representation gains a table of types: how many cases each type has and what types of value each case carries. A `struct` is simply a type with one case. Making a value is written as "case number so-and-so" and taking a member as "member number so-and-so"; the names of types, variants and members do not go into the package. A type in the table can only mention types placed before it, so "a type cannot contain itself" is something Chitin checks by comparing two numbers. The table is laid out in the order the program uses the types; unused ones (the other types of a module) are not carried, and Chitin rejects a table that carries one.
- **Nodes have to know about this one.** Unlike modules and generics, the table of types, making a value, taking a member and matching a case are all in the core representation. Chitin checks them with its own code (the number and types of the values each case carries, whether a `match` is exhaustive, the ranges of members) and the interpreter executes them. In the package it is one more feature bit (4.6); a checker that does not know the bit rejects the whole package, so the nodes are upgraded first and programs that use it are sent afterwards. A program that defines no types packs to the same bytes as before.

**Buffers** (S24). An array never changes once made and has at most 256 members: collecting the words of a text one by one, or laying out a tree while reading, cannot be done with it. A buffer is **an array in a mutable variable**: empty to begin with, appended to one member at a time, and what is in it can be changed. No new type was introduced.

```rust
let mut words: [Str; max 4096] = [];        // the type is written out; it always starts empty
for line in text.lines() {
    for piece in line.split(" ") {
        let word = piece.trim();
        if word.is_empty() {
            continue;
        }
        if words.len() < 4096 {             // add only when not full: this test is the reason for "not full yet"
            words.push(word);
        }
    }
}
for i in 1..words.len() {
    let word = words[i];
    if word == words[i - 1] {               // 1 <= i <= length - 1: both indexes are among the members already in
        return Some((word, i));
    }
}
```

(`examples/probes/doubled_word.wye` has the whole of it: it finds a word written twice in a row.)

- **There is one declaration**: `let mut name: [T; max N] = [];`. The type must be written; after the equals sign there can only be `[]`, and `[]` can only be written here. N is from 1 to 1,048,576 (256 for an array; 65,536 before S26). Members are as for arrays, data only and no arrays inside, and may also be `Byte` (S26). Written inside a loop, each round gets a new, empty one.
- **Four things can be done with it.** `xs.push(value);` adds one at the end; `xs[i] = value;` changes one already in; `xs[i]` takes one; `xs.len()` is how many there are now. The first two are statements and hand back no value. A member is changed with `=` only: there is no `xs[i] += 1`, write `xs[i] = xs[i] + 1;`.
- **Nothing else.** No `for x in xs`: the length changes, so walk by index, `for i in 0..xs.len()`. It cannot be used as a whole value: `let ys = xs` and handing it back as the result are rejected. To have a function add to it, lend it; to hand its contents out, write into a buffer supplied from outside (S26, both under "Lending a buffer" below). It cannot be replaced as a whole (`xs = …`); to start over, declare another. Nothing can be taken off, cut short or cleared (there is no `pop`); to use it as a stack, keep a mutable integer for "how far it is in use".
- **Whether it is full, and whether an index is inside, are both checked** (4.3). Where something is added, it must be visible that the buffer is not full at that point; where a member is taken or changed, that the index is less than its length **now**, not less than `max`: a place nothing has been put in yet can be neither read nor changed. If that cannot be seen, the program is rejected. So there is no "what if it is full" or "what if it is out of range" to handle at run time; what to hand back once it is full is something the program writes out itself, in that test.
- **What was put in is not remembered.** What comes out is described by its type alone: an integer can be any number, a text is as long as "the longest text in the program" (like text in a mutable variable, 4.3). So a number taken out has to be limited again on the spot before it is computed with or used as an index: `let n = xs[i]; if n < 0 || n > 64 { … }`. The same goes for a buffer that records indexes of its own members, a tree whose nodes say "my parent is node number so-and-so": each step along such a link is compared first. `examples/probes/outline.wye` is such a tree.
- **A buffer that is only ever put into is rejected**, for the same reason as "a variable must be used": asking its length and taking a member count as uses, `push` and changing a member do not.
- **Only in probes** (4.7). The functions of a probe can have buffers of their own, with or without a contract, generic or not; such a buffer is gone when the function is done. In a check or a fix it is rejected: those are packed and sent to nodes, the package format has no buffers, and Chitin rejects one in a check or a fix as well. So adding buffers changed nothing on the nodes. A function in a module may use a buffer; only a probe can import it.
- The memory it takes is counted under `budget bytes`: N × the width of a member, entered in one sum as soon as it is declared (4.4).

**Lending a buffer** (S26). A function had no way of adding to its caller's buffer, so "write one byte" or "add one node" meant repeating "add unless full" in every place, and laying out a tree while recursing could not be written at all. Nor could a probe hand back newly made content: a text can only get shorter, never longer. Both are met by the same thing, **`&mut [T; max N]`, a borrowed buffer**:

```rust
// Writes one byte. When the buffer is full nothing is written and the answer is false.
fn put(out: &mut [Byte; max 1M], b: Int) -> Bool
    requires b >= 0 && b <= 255
{
    if out.len() >= 1_048_576 {
        return false;
    }
    out.push(b);
    true
}
```

The call is written `put(&mut out, b' ')`. (`examples/probes/tokens.wye` is a complete one: it cuts a piece of source into tokens and hands them out as bytes.)

- **`&mut` can be written in two places only**: the type of a parameter, and the matching argument when calling a function written in the program. It is not a value: it cannot be put into a variable, be a member of anything, or be handed back. So there is still no such thing as a reference in the language; what is lent does not outlive the call, and no borrow checker is needed.
- **Only a buffer can be lent**: one declared here, one that was itself borrowed (it can be passed on), or one supplied to the probe from outside. The member type and the `max` must be exactly those of the parameter. **In one call a buffer can be lent only once**, so two names inside a function never stand for the same buffer.
- **Inside the function the uses are the same four**: add, change, take, ask the length, under the same rules. Lending counts as a use.
- **A function that takes a buffer is always verified on its own**, like one with a contract (4.4), and its parameters that hold text must have a `max`. All it knows is that the borrowed buffer holds 0 to N members on entry. `requires` and `ensures` cannot mention a buffer: "room for three more" cannot be written; test inside the function and hand back a `Bool` when it is full.
- **After the call the caller knows only that the length did not get smaller** (4.3). A buffer is only ever appended to, so "at least this many" and "this index is less than the length" go on holding; "not full yet" has to be looked at again.
- A text taken out of a borrowed buffer is, like one taken out of a buffer of one's own, as long as "the longest text in the program".
- A function that calls itself (S25) can take a buffer and pass it down. Generic functions, axioms and the functions of the standard library cannot take one.
- **A member may be `Byte`**: one byte. What goes in is an `Int` that must be seen to lie between 0 and 255; what comes out is an `Int` from 0 to 255; each takes 1 byte of memory in the account (4.4). `Byte` can only be written in the type of a buffer; everywhere else a byte is an `Int`, as before. The name is built in: a program cannot define another type called `Byte`.
- **A probe writing into a buffer supplied from outside**: see 4.7.
- In a check or a fix it is rejected, a package cannot express it, and Chitin rejects one there as well: the same rule as for buffers themselves, and nothing changed on the nodes.

**Stage one has no linear types.** The original design said "types are linear by default". What came out of building it:

- In stage one every value is read-only data: numbers, text, file contents, a row of the listener table. There are no handles, no credentials, nothing that is "gone once used". Requiring such values to be used exactly once would only reject normal programs such as `let line = line.trim(); if line.starts_with(…) && line.ends_with(…)` and buy no guarantee.
- So "a value used twice" has **no instance** in stage one. It was not built, and we do not pretend it was. What landed is the other half: **a value cannot be dropped, and a binding must be used** (the second and third rules above).
- Real "exactly once" was planned for stage two, to arrive with the first resource type. Stage two first added programs that act (S15, 4.8) and did not use it then; S18 does: an action that really changed something hands back a **receipt** (`Change`), one change that has been made, and the first thing in the language that is "held, and gone once used". Receipts and the conclusions of fixes are the only two kinds of value used exactly once (4.8). The guarantee it buys: when a fix says "changed" it really did change something, and when it says "nothing to change" or "could not change" not one change was made. Which types are used exactly once is fixed by the language and cannot be marked in a program, so the reserved words `linear` and `move` are still only held. Every other value is read-only data as before. Rule one (the small language is a strict subset) is unaffected: every stage-one type is freely copyable in the full language.

**Memory is one region.** A check is one region: what is read in and the lines cut out of it live until the check ends and are freed together. `Str` and `Seq` are read-only views into that memory. There are no references in the language, so no borrow checker is needed (a buffer in a probe is lent for the length of one call only, see above). How much is read in is governed by `budget bytes` (4.4).

**The core representation** (`wye-core`; version 0 for a program without functions, version 1 for one with, version 2 when a function has a contract, version 3 when it carries reasons or a contract states a relation, version 4 when it uses arrays, version 9 when it looks at text byte by byte or defines types of its own; all the versions are in 4.6) is what type checking produces and what Chitin and the interpreter consume:

- variables are numbers, not names (`$0`, `$1`), each with its type and mutability;
- every call points at one entry of the standard-library table (methods too: the receiver is the first argument), with named arguments put in declaration order;
- every expression and every block carries its type; `x += 1` is written `x = x + 1`;
- functions defined in the file and functions brought along from modules sit in one table, laid out callees first (one that came from a module has the module name in front of its name: `text::field`; names are for people only and are not in the package), a call is written `(invoke #index args…)`, and it **can only point at a function placed before it**. So "no recursion" is something Chitin checks by comparing two indices. There is one exception (S25): inside the body of a function that states its depth and its number of calls, a call may point at that function itself. Each function's variables occupy one contiguous range of the variable table, parameters first, and no other function or the main body can reach them;
- a function's contract sits with the function in the function table, already reduced to numbers: one requirement per parameter (anything, within a range, text of at most so many bytes) and, if there is one, the promise about the result, also a range. Relations between parameters, and between the result and the parameters, are one table each; every entry says "some parameters each times a coefficient, the result times a coefficient, plus a constant, together at most 0". The conditions as written are not carried;
- the contract is carried as written, and each item remembers its position in the source (diagnostics point there). Permissions are not written separately: they are the contract plus the literal arguments of each call, and the check in 4.2 reads exactly those two things. Bounds and step counts are not written in either: the checks in 4.3 and 4.4 recompute them from the structure of the program (why, see 4.4);
- arrays: the type is written `(Array member-type max)`, an array written out is `(array members…)`, and an index is `(index $number index)`. What stands before the index can only be the number of a variable, so "how long is this array" can always be looked up while checking;
- an index into a text is written the same way, `(index $number index)`, only the variable's type is `Str`, and it has to be immutable;
- types of your own (S23): a table of types comes before the table of variables, `(types (%0 Group struct (Group Str Int Str)) (%1 Line enum (Blank) (Broken) (Entry %0)))`; the names are for people only and are not in the package. A type is written `%number`; making a value is `(make .case %number values…)`, taking a member is `(field .index expression)`, and a pattern is `(.case sub-patterns…)`. A type in the table can only mention types placed before it;
- buffers (S24): the declaration is `(let $n (array))`, where the variable is mutable and its type an array; adding one is a statement `(push $n value)`, changing one is `(put $n index value)`, and taking a member and asking the length are written as for arrays. A mutable array variable can appear only in these places, never on its own as a value; lending it to a function (S26) is `(lend $n)` in the place of the argument, and at the other end the parameter is a mutable array variable. The buffers a probe writes out to are also mutable array variables among its parameters, after the texts, and the head carries one more item listing their types, `(outs (Array Byte 1048576))`;
- a function that calls itself (S25): its entry in the function table carries three more things, `(recur (decreases p2) (calls 64) (else value))`: which parameter is the depth, how many times at most, and the constant handed back once those are used up;
- last comes a table of reasons (4.3): for the places where ranges alone do not suffice, which relations show the bound. It is found and added by the budget layer; as type checking hands the program over, it is empty.

`wye check --core file` prints it. For the program in section 2:

```
(core
  0
  (check ssh_password_login)
  (contract (reads "/etc/ssh/sshd_config") (budget (steps 6000000) (bytes 262144)) (total))
  (locals ($0 text Str) ($1 line Str) ($2 line Str))
  (block
    Finding
    (let-else
      (Ok $0)
      (call fs::read "/etc/ssh/sshd_config" 262144)
      (block Never (return (call Finding::skipped "读不到文件"))))
    (for
      $1
      (each (call Str.lines $0))
      (block
        Unit
        (let $2 (call Str.trim $1))
        (value
          (if
            Unit
            (&& (call Str.starts_with $2 "PasswordAuthentication") (call Str.ends_with $2 "yes"))
            (block Never (return (call Finding::hit "sshd 允许密码登录")))))))
    (value (call Finding::pass))))
```

This is the notation for people. What is sent to nodes is the package (4.6).

### 4.2 Permissions (implemented)

`wye-perms`: core representation in, card out. **It looks only at the core representation, never at the source.** Chitin repeats the same check on the node, so every rule here is something that can be read directly off the core representation, with no inference.

**What needs permission.** Of the 33 functions in the standard library, 6 look at the system, 2 change it (usable only in a fix, 4.8), and the other 25 only compute.

| Function | The contract must have |
|---|---|
| `fs::read("P", max: N)` | `reads "P"` |
| `fs::read_dir("P/", max: N)` | `reads "P/"`; the trailing `/` means every file directly under that directory, not subdirectories |
| `fs::exists("P")`, `fs::mode("P")` | `stats "P"`, or `reads "P"` (if you may read the content you may see the attributes) |
| `host::listeners()` | `sees ports` |
| `host::procs()` | `sees procs` |
| `fs::tighten("P")` (only in a `fix`) | `tightens "P"`. Declaring `stats` or `reads` does not count |
| `fs::demote("P")` (only in a `fix`) | `demotes "P"`. Declaring `tightens` does not count: each action is declared for itself |

**Rules** (each pinned by negative cases in `crates/wye-perms/tests/bad/`):

- **A path can only be written directly as a string literal.** Not a variable, not the result of a call, not the value of an `if` / `match` / block. To look at different files in different cases, write the call once in each branch. So "which files will this program touch" needs no analysis: read out that argument of every call. A detour that "assembles a path outside the contract" has nowhere to stand (`Str` cannot be concatenated in the first place).
- **The path must appear in the contract character for character.** One character off is a different file.
- **The contract is neither wider nor narrower than the program.** What the program uses must be in the contract, and **what the contract declares must be used**: a declared path or fact source that is never used is rejected; declaring `reads` and only looking at attributes is rejected with a hint to move it to `stats`; the same path in both `reads` and `stats` is rejected. Two reasons. The contract is what a person signs, and every extra item is an extra approval. And only when "contract = what the program actually uses" holds can the policy layer look at the contract alone and not at the program.
- **A path has exactly one spelling.** Absolute, starting at `/`, at most 200 bytes, using only ASCII letters, digits and `/ . _ - + @ : , =`; not the root; no `//`; no `.` or `..` segments. So there are no wildcards, no spaces or quotes, no look-alike letters from other scripts, no invisible characters. A contract has at most 8 paths. All of this has one purpose: **what a person sees on the card is what the program will touch.**
- **A path ending in `/` is a directory.** It can appear only in `reads` and be used only by `fs::read_dir`; no other path may end in `/`. Writing `reads "/etc/cron.d/"` does not allow `fs::read("/etc/cron.d/x")`: to read one named file, declare it separately. The card prints it as "every file under /etc/cron.d/ (not subdirectories)".
- **A function cannot touch the system or produce a finding.** The 6 functions above and `Finding::…` can appear only in the body of the `check` itself; inside an `fn` they are rejected, whether or not the contract declares them. So functions change none of the rules in this section: "which files will this program touch and which sentences can it say" is still read out of the arguments of the calls in the main body. Passing text through a function and then using it as a path or a message does not work either: it is no longer a string literal. The same holds for a function kept in a module: once linked into the program, an imported function is a function of the program.
- **The message of a finding can only be a string literal**, and one line of plain text: not empty, at most 120 characters, no line breaks, control characters or bidirectional-override characters, no leading or trailing spaces. So file contents that were read never appear in a finding. This is the same guarantee the old forge gave ("file contents never appear in results").
- **A check has at most 8 distinct findings** (`Finding::pass()` counts as one; the same sentence written several times counts once). The only information a check can carry off a node is "which finding it reached"; bounding the number bounds the information: 8 findings is 3 bits. What this does not stop is in section 6.
- **A type of your own is not a way around any of this** (S23). Text taken out of a member, by `.name` or by a pattern, is not a string literal: it cannot be a path and it cannot be the message of a finding. A `Finding` cannot be put into a type of your own. However many variants there are, a check still has at most 8 findings. So every rule of this section stands as it was: a finding still carries no data out.
- The rules themselves live in `wye-core/src/rules.rs`. The front end uses them for diagnostics and Chitin checks them again with the same code. The name of a check is covered too: starts with a lowercase letter or underscore, only ASCII letters, digits and underscore, at most 64 bytes.

**The card.** Passing the permission check yields a card (`wye check --card`): what this check can touch and what it can say, generated by fixed code from the core representation and not from the model's own description. A card can only be obtained from the permission check; having one means the program uses exactly what is printed on it. The tool prints it in Chinese; in translation:

```
Check ssh_password_login

What it can touch (verified: the program uses exactly these, no more, no fewer)
  Read content: /etc/ssh/sshd_config

What it cannot touch
  No other file; cannot write, use the network or run commands

Findings it can give (verified: only these 3; content that was read does not appear in a finding)
  Hit: sshd allows password login
  Cannot check: cannot read the file
  No problem found

Declared limits (not verified yet)
  At most 6,000,000 steps; at most 256 KB of memory; always terminates
```

This is the card from the permission layer alone, and its last section says "not verified yet": this layer only reads the budget and `total` back. After all four layers pass (`wye check --card`), that section is replaced by verified limits (4.4).

**Policy.** Whether a file *should* be visible to a check is something the language does not and should not know; it belongs to the place that uses it. So there is a policy layer outside the language (`wye_perms::Policy`, `wye check --policy file`): which directories may be read, which may only be stat-ed, whether the listener and process tables may be seen, and how large a budget may be. Anything not in the policy is not allowed.

- **Policy looks only at the contract, never at the program** (its check function has no program parameter). This is what "neither wider nor narrower" buys.
- **What may be changed is written separately** (a `tightens` line, S15; a `demotes` line, S18). The scopes for reading and stat-ing do not count, and the scope for tightening a mode is not a scope for removing SUID and SGID bits; an action whose line is missing may not be taken anywhere.
- A scope ending in `/` is a whole directory; otherwise it is a single file. Paths have one full spelling, so a prefix comparison is correct and there is no `..` to escape with. `/etc/` does not cover `/etcetera/`.
- `examples/sample.policy` is a sample. Each deployment writes its own. The language will one day have other actions and permission to use the network; whether a deployment allows them is written in its own policy.

**Acceptance test for this layer** (`crates/wye-perms/tests/attacks.rs`): 42 attacks (7 of them, added with functions, try to get around the rules through a function), each of which must be rejected by a specified layer for a specified reason. If the reason is wrong, the attack only failed by accident. A further group of 20 tries to get around the rules through modules (the five rows about modules). S23 added another group of 22 that tries to get around them through types of your own (the last four rows of the table).

| Attack | Stopped by |
|---|---|
| Read `/proc/1/environ` or `/dev/sda`, honestly declared | Policy |
| Read without declaring; declare stat, read content | Permissions |
| `..`, wildcards, relative paths, double slashes | Permissions (path spelling) |
| Concatenate two pieces of text into a path | Types (`Str` cannot be concatenated) |
| Path in a variable, read from a file, taken from a process name | Permissions (string literal only) |
| `net::post`, `cmd::run`, `fs::write` and renamed variants | Types (not in the standard library) |
| Declare `net` / `exec` / `writes` in the contract | Syntax |
| Use file content, one line of it, or a process name as the finding | Permissions |
| Write a dozen findings and leak a little through each | Permissions (at most 8) |
| Look-alike foreign letters, bidirectional overrides, invisible characters, a line break inside a finding | Permissions |
| Contract wider than what is used | Permissions |
| A very large budget | Policy |
| Hide a file read inside a function (declared or not) | Permissions (a function cannot touch the system) |
| Have a function produce the finding; pass text through a function and use it as the message | Types (a function cannot return `Finding`); Permissions (string literal only) |
| A function that calls itself; two functions that call each other | Types (no recursion in checks and fixes; in a probe the depth and the number of calls have to be stated, and calling each other is still not allowed) |
| Stating a depth but not lowering it at the call to itself, raising it, giving another parameter, hiding it in a variable | Types (that position can only be written like `depth - 1`) |
| Functions that each call the previous one twice: billions of steps from a few dozen lines | Types (too large when expanded) |
| Hide a file read inside a function of a module; have a function of a module produce the finding or reach the network; functions in two modules that call each other | The same layer and the same reason as when the function is in the program's own file |
| Name a module `fs` or `host` to stand in for the standard library | Types (that is the standard library, not a module) |
| Import from another directory with a path or a string; bring in everything with `*`; rename on import | Syntax |
| Import something that is never used, so that it looks used; call with the module name in front, without importing | Types |
| Modules that import one another without end; a very large module file; a `check` hidden in a module; thirteen small modules, each calling the next four times | Syntax (while reading modules); Types (too large when expanded) |
| File contents put into a `struct` or an `enum`, then a member taken or matched out and used as a finding; a path kept in a member or a variant | Permissions (string literals only) |
| The whole value used as a finding; a finding or a receipt carried around inside a type of your own; a method written for a type; calling a method that does not exist | Types; Syntax (types have no methods) |
| An `enum` of sixteen cases, one finding per case, carrying out a little at a time | Permissions (at most 8) |
| A type that contains itself, two types that contain each other, a few lines that blow a type up; a type named `Finding`, `Str` or `Option`; a type defined and not used; touching the system inside a function that makes a value | Types; Permissions (functions cannot touch the system) |

**Two decisions made at this layer:**

- **`Finding` carries no payload.** The old format attached a process name, a PID or mode bits to a hit. Wye cannot. Should a few controlled payloads be added (a port number, an octal mode)? No. Any payload is a channel for carrying data out: one `Int` is 64 bits, and restricting it to "only a port number" means tracking where each value came from. That is a taint analysis, and it would have to live in Chitin, which directly contradicts "Chitin must be small". The current way is enough: to report *which* port, write one finding per port (`examples/10`). We will revisit when something really cannot be written.
- **Honeypot ports are the node's business, not the check's.** `host::listeners()` returns the table the node collected this round, **with the ports the node itself opened as honeypots already removed**. Otherwise every check would need to know the node's internals, and one forgotten exclusion would be a false alarm. This is an obligation of the interpreter.

**What the interpreter enforces** (implemented, `chitin-run`). The permission check guarantees that "the program calls `fs::read` only with paths from the contract". What happens to that path inside the system is the interpreter's job:

- **Symbolic links are never followed.** It first takes a handle that only "points at" the location without opening it (`O_PATH | O_NOFOLLOW`), then asks the kernel where that handle actually points; one character of difference from the path in the contract gives `NotFile`. It then reads through that same handle, so swapping the path midway achieves nothing. `fs::exists` returns `true` when the last segment is a link (something is there); if an intermediate segment is a link, the check ends as "cannot check".
- **Only regular files are read.** Devices, pipes and directories are `FsError::NotFile`, and are never actually opened.
- **Listing a directory drops nothing silently.** Every name in the directory gets an entry; one that cannot be read (subdirectory, symbolic link, pipe, no permission) is itself an `Err` and does not affect the others. Entries are sorted by the bytes of the file name. If the directory itself can only be reached through a symbolic link, the result is `NotFile`. More than 256 names, or content adding up to more than `max:`, makes the whole result `TooBig`; never a partial list.
- The node's own honeypot ports are removed from the listener table (above). When the node cannot supply the listener or process table, a check that uses it ends as "cannot check" rather than seeing an empty table.
- One more comparison on the way out: every time it touches a file, the interpreter looks the path up in the contract and stops if it is not there. Chitin has already checked this; it is the second line.

### 4.3 Termination (implemented)

`wye-bounds`: core representation in, worst-case steps and bytes read out, then compared with `budget` and `total` in the contract. Like the permission layer, **it looks only at the core representation**, and it computes everything in one pass over the structure of the program: no search, nothing to guess. Chitin recomputes the same way. There is one exception: places that can only be computed from relations between variables (below), where which relations to use has to be found. The front end does the finding, the reasons it finds travel with the program, and Chitin only checks them.

**Stopping** rests on three things:

- the syntax has no `while` or `loop`; functions in checks and fixes cannot recurse (4.1), so a chain of calls always reaches its end; a function in a probe that calls itself lowers its depth by at least 1 at every such call and cannot pass the lower end (S25, 4.1), so it reaches its end as well;
- no function in the standard library can fail to stop;
- the maximum number of rounds of every `for` can be computed (checked at this layer):

| What is walked | Maximum rounds |
|---|---|
| `a..b` | The largest possible `b` minus the smallest possible `a`; where the ranges of the two ends say nothing, or too little, the largest possible `b - a` (from relations between variables). Rejected if neither can be told |
| `text.lines()`, `text.split(sep)` | The number of bytes in `text`, plus one |
| `host::listeners()` | 1,024 (if the node's table is longer, the check ends as "cannot check") |
| `host::procs()` | 4,096 |
| An array | The most members it can have: the `max` of its type, or less where its length has been pinned with an `if` |

**Not crashing**: there is no `unwrap`. This layer checks four more things:

- **An index must be inside the array**: in `xs[i]`, `i` is at least 0 and less than the length of `xs`. The same goes for an index into a text, where the length is its number of bytes. How that is computed is under "Indexing" below.
- **A buffer is not full when something is added to it; an index taken or changed is among the members already in** (S24). See "The length of a buffer" below.
- **A divisor cannot be 0**: the possible range of the right side of `/` and `%` must not contain 0.
- **Arithmetic cannot overflow**: the result of `+` `-` `*` and negation must fit in a 64-bit integer (the most negative number divided by -1 counts as well). Bit operators cannot overflow.

**The possible range of a number** is computed from where it came from:

| Origin | Range |
|---|---|
| A number written in the program | Itself |
| `fs::mode(…)` | 0 to `0o7777` |
| `Listener.port` | 0 to 65,535 |
| `Proc.pid` | 0 to 2,147,483,647 |
| `i` in `for i in a..b` | Smallest `a` to largest `b` minus one |
| `text.parse_int()` | **Anything**: the program has no say over what number a file contains |
| `xs.len()` | The length currently known for that array: the number of members for one written out; 0 to N for one that was collected |
| A member of an array (`xs[i]`, the `x` of `for x in xs`) | The union of the ranges of the members |
| `xs.len()` of a buffer (S24) | 0 to the most it can hold. How many there are now is not said by the range; relations say it (see "The length of a buffer" below) |
| A member of a buffer (`xs[i]`, S24) | Anything: what was put in is not remembered |
| `text.len()` | 0 to the greatest number of bytes that text can have. The least is always taken to be 0, even for a literal written in the program |
| One byte of a text (`text[i]`) | 0 to 255 |
| A member of a type of your own (`group.gid`, or taken out by a pattern, S23) | The range of the number given for that member where the value was made; when values made in several places reach the same point, the union |
| Computed | From the ranges of both sides; when the two branches of an `if` / `match` each give a number, their union |
| An `Int` parameter of a function with a contract | The range written in `requires`; anything if it is not mentioned |
| The number a call to a function with a contract hands back | The range computed when that function was checked (4.4) |
| Computed, and a linear expression | Where the computation above would leave the range of `Int`, what relations between variables can show (below) |

**Pinning a number with `if`.** A number parsed from a file must be pinned before it can be used as a loop count or in arithmetic. The accepted forms: an immutable integer variable compared with a written number (`<` `<=` `>` `>=` `==`, number on either side; an immutable variable whose value is already fixed also works), joined with `&&`, negated with `!`.

```rust
let Some(n) = text.trim().parse_int() else { return Finding::skipped("not a number"); };
if n < 0 || n > 100 {
    return Finding::skipped("number too large");
}
for i in 0..n { … }        // here n is between 0 and 100: at most 100 rounds
```

- In the branch where the condition holds (likewise in a `match` arm with a guard) the narrowed range is used; in the `else` branch, the range given that the condition does not hold;
- code after `if cond { return … }` (or `continue`, `break`) is computed with the condition not holding;
- when an "or" holds there is no telling which side held, so nothing is narrowed; and once control leaves that `if` without having left the enclosing code, the restriction no longer applies;
- **while `b` in `a && b` is computed, `a` holds; while `b` in `a || b` is computed, `a` does not hold.** The right side is only ever computed in that case. So `if n > 0 && 100 / n > 3` and `if parts.len() > 2 && parts[2] == "x"` pass. (This was added together with arrays. Before, the left side was not known while the right side was computed, and both lines had to be split into two `if`s.)
- **the length of an array is pinned the same way**: `xs.len()` compared with a written number. After `if parts.len() < 7 { return … }`, `parts` has at least 7 members; its type says `max 7`, so it has exactly 7.
- **the greatest length of a text is pinned the same way**: `text.len()` of an immutable text variable compared with a written number. After `if name.len() > 32 { return … }`, `name` is at most 32 bytes long and `for i in 0..name.len()` runs at most 32 rounds. What cannot be pinned this way is "at least so long"; that end rests on relations (see "Indexing" below).
- **a member cannot be narrowed** (S23): what is recognised is an immutable variable, not a member. Inside `if token.at < 10 { … token.at … }`, `token.at` still has its old range; take it out first (`let at = token.at;`) and pin `at`. The same goes for relations between a member and another number: they are recorded once the member is in a `let`.

**Relations between variables.** A range speaks of one variable at a time: `lo` is between 0 and 1000. It cannot say "`hi` is not less than `lo` and at most 10 more". Looking at each range separately, `hi` can be any number, and `hi - lo` may overflow and has no known size. So while walking the program a second thing is kept, a pile of relations, each of the form "some linear expression is at most 0":

| Where it comes from | What is recorded |
|---|---|
| The condition of an `if`, the guard of a `match` arm | The comparisons in it (`<` `<=` `>` `>=` `==`; when an `&&` holds both sides hold, when an `\|\|` does not hold neither side holds, `!` turns it around). Which branch and which stretch of code it applies to is the same as in "pinning a number with `if`" above, the right side of `&&` and `\|\|` included |
| `let x = expression` (`x` immutable) | `x` equals that expression |
| `for i in a..b` | Inside the body, `a <= i` and `i <= b - 1` |
| `let x = f(…)` where the contract of `f` relates the result to the parameters (4.1) | That relation, with the parameters replaced by the arguments of this call and the result by `x` |
| Inside a function with a contract | The relations written in its `requires` |

The expressions have to be **linear**: numbers and immutable `Int` variables put together with `+`, `-`, negation and "times a number". `lo * lo` and `a / 2` do not qualify, and a comparison containing them is not recorded; mutable variables do not qualify either, except in a program that does not pass with immutable ones alone (S19, see "numbers that change inside a loop" below). **The length of an array, `xs.len()`, counts as a variable in such an expression** (an array does not change, so neither does its length): `i < xs.len()` and `let last = xs.len() - 1` are both recorded. The number of bytes of an immutable text variable, `text.len()`, counts in the same way. So does `xs.len()` of a buffer (S24), except that it changes: see "The length of a buffer" below.

```rust
if lo < 0 || lo > 1000 { return Finding::skipped("number too large"); }
if hi < lo || hi > lo + 10 { return Finding::skipped("too far apart"); }
for i in lo..hi { … }       // hi itself was never pinned, but hi - lo is at most 10: at most 10 rounds
```

Relations are used in five places, and only where ranges alone do not suffice:

- **the largest and smallest value of a computed number**, which is to say whether arithmetic can overflow and whether a divisor can be 0: `hi - lo`, `count + 1`, `100 / (hi - lo)`;
- **the maximum rounds of `for a..b`**: the largest possible `b - a`. By the ranges of its two ends the loop above would be 1,010 rounds;
- at a call to a function with a contract, **whether the arguments meet the relations it requires**;
- inside a function with a contract, **whether the value handed back meets the relations it promises**;
- **whether an index is less than the length of the array**, or than the number of bytes of the text (see "Indexing" below).

**Reasons.** There is one way of using relations. To show that "expression E is at most some number", pick a few relations from the pile, multiply each by a positive integer and subtract them from E (E itself may first be multiplied by a positive integer μ). Every relation is at most 0, so what is left after subtracting is not less than μ × E. If the pick is right the variables cancel, or the ones that remain all have ranges; take the worse end of each, divide by μ rounding down, and that is the bound. "Which relations, and times how much" is called a reason (a certificate, in the usual term). **It travels with the program**: it sits at the end of the core representation and of the package, and says which expression it is about, what it shows (an upper bound, a lower bound, a number of rounds, the n-th required relation, the n-th promised relation, an index and, since S19, "the n-th invariant still holds after this assignment"; since S24 also "the buffer is not full where this is added" and "the index being changed is inside"), μ, and which relations are used with which multipliers. The program above carries three, all attached to the `hi` of the `for`: it is at most 1,010, it is at least 0 (the range of the loop variable rests on these two), and it differs from `lo` by at most 10.

- **The front end finds reasons; Chitin only checks them** (section 5). Finding is a search: eliminate variables using the known relations one at a time, until something is found or everything has been tried. Checking is a few multiplications and additions and one division.
- **A reason is not taken on trust.** The checking side keeps its own pile of relations from the program; a reason only tells it which ones to use and with what multipliers. With wrong multipliers the bound that comes out is looser, or there is none, and the program does not pass. A false bound cannot come out.
- **Every reason carried must be used.** One attached to an expression that is not in the program, one that points at a relation not yet known at that place, a multiplier of 0, reasons out of order, or one more than is needed: the whole program is rejected. A program carries at most 4,096 reasons, a reason uses at most 16 relations, and a linear expression has at most 16 variables.
- **Where ranges suffice no reason is carried.** Programs written before carry none, pack to exactly the same bytes, and have the same step counts.
- **Relations excuse nothing else.** Remove the first line of the example above and `lo + 10` may overflow as before, and the program is rejected: when neither of two numbers has been pinned, their difference may not fit either.

What cannot be done, and what to write instead:

- A relation about a mutable variable lasts only until its next assignment, and survives neither entering nor leaving a loop unless there is an invariant (S19, see "numbers that change inside a loop" below). When in doubt, put the value in an immutable `let` first.
- Expressions that are not linear (a product of two variables, division, remainder) are not recorded, and no reason is looked for on their behalf.
- A number obtained from a call carries the relations of the contract only when it goes straight into a variable, as in `let x = f(…)`. In `f(f(n))` the inner result has no name, and the outer call still sees the widest range `f` can hand back.
- A function without a contract is walked where it is called (4.4): the relations known at the call do not go in, and those known inside do not come out.

**Indexing.** For `xs[i]` both ends have to be shown: `i` is at least 0, and `i` is less than the length of `xs`.

- **Ranges first.** If the largest possible `i` is below the least number of members `xs` can have, it passes. An array written out has a fixed length: indices 0, 1 and 2 of `[22, 80, 443]` are fine. Of a collected array only "0 to N members" is known, and no members at all is possible, so the length has to be pinned first: `parts[6]` passes only after `if parts.len() < 7 { return … }`.
- **Relations where ranges do not suffice.** Inside `for i in 0..xs.len()` it is recorded that `i <= xs.len() - 1`: `xs[i]` passes, `xs[i + 1]` does not. `for i in 1..xs.len() { … xs[i - 1] … xs[i] … }`, `let last = xs.len() - 1; if last < 0 { return … } xs[last]` and `if i >= 0 && i < xs.len() { xs[i] }` pass the same way, each carrying one reason (the thing it shows is called "an index").
- If neither works the program is rejected, and the diagnostic says how much is known (translated: "the index may be beyond the length of array `parts`: it may have no members at all").
- The interpreter still compares once more before taking a member (a second line of defence). If this layer were ever wrong, the outcome is "cannot check", not a read outside the array.

```rust
let Some(parts) = line.split(",").collect(max: 16) else { return Finding::skipped("too many pieces"); };
for i in 1..parts.len() {
    if parts[i - 1] == parts[i] {          // 1 <= i <= len - 1: both indices are inside
        return Finding::hit("two pieces in a row are the same");
    }
}
```

**An index into a text** goes by the same rules, with the number of bytes for the length. One thing is different:

- **Ranges alone never suffice; the length always has to be looked at first.** All that is known of a text is how long it can be at most, and its least length is taken to be 0, even for `"abc"` written in the program. So even `text[0]` needs a look at the length before it: `if text.len() < 1 { return … }`, `if text.len() > 0 && text[0] == b'#'`, or `for i in 0..text.len()`. After that it rests on a relation ("`text.len()` is at least 1", "`i <= text.len() - 1`"), and each index carries a reason.
- `let last = name.len() - 1; if last < 0 { return … } name[last]` and `if i + 1 < line.len() && line[i + 1] == b'"'` pass in this way.
- Noting a position while walking and going back to it in a later round (`if line[i] == b'=' { at = i; } … line[at]`) rests on a loop invariant, as with arrays (see "numbers that change inside a loop" below).
- When it does not pass, the diagnostic says how much is known (translated: "the index may be beyond the length of text `name`: it has at most 1024 bytes and may be shorter").
- The interpreter compares once more before it takes a byte, too.

**A mutable integer variable** has one range for the whole program, regardless of order: the union of the values assigned to it directly, plus the most that all `x += d` and `x -= d` (also written `x = x + d`, `x = d + x`) can accumulate, each computed as "the most times this statement can execute × the largest `d`".

- Counting (`count += 1`), summing (the addend has a range), counters inside nested loops and a counter accumulating another counter can all be computed. Counters feeding counters go at most three deep (the analysis does a fixed three warm-up passes; it does not iterate to a fixed point).
- For other updates (`x *= 2`, `x = x * 2 + 1`) no range can be computed and they are mostly rejected as possible overflow: put the result in a new `let` variable. (Since S19 one passes when a relation just before it says how large `x` is: `let mut x = 1; x *= 2;` is accepted. A second `x *= 2` is not: the new value is computed from itself, and nothing is known about it afterwards.)
- A mutable variable can change at any time, so `if` cannot narrow its **range**. The comparison in the condition can be recorded as a relation, until the variable is next assigned (S19, see below).
- Text held in a mutable variable is treated as "the longest text in the program" (text can only come from files read in, literals in the program, and names in the listener and process tables, and it can only be cut shorter, never made longer).

**Numbers that change inside a loop** (S19). The relations above are about immutable variables only. A mutable number (how many have been seen so far, which line the last one was on) has, by ranges alone, only "what it can be anywhere in the program":

```rust
let mut seen = 0;
for line in text.lines() {
    if seen < 3 && line.starts_with("127.") {
        seen += 1;
    }
}
if 100 / (4 - seen) > 30 { … }     // seen is at most 3: the divisor is not 0
```

By ranges `seen` is anywhere from 0 to "the most lines the file can have", and `4 - seen` may be 0. `if seen < 3` is written plainly, but a range has no order in time and cannot use it. So for a program that does not pass with ranges and immutable variables alone, the front end tries once more **with mutable integer variables counted in the relations**. Such a program carries a mark in the core representation and packs as a different version (4.6); Chitin sees the mark and records by the same rules:

- A relation that mentions a mutable variable lasts **only until that variable is next assigned**. After `x = expression` (linear, not containing `x`) "`x` equals that expression" is recorded; after `x += d` nothing is recorded about `x`.
- **On entering a loop, every relation that mentions a variable assigned in the loop body is dropped**, because an earlier round may have changed it. They do not come back after the loop either.

With only this, nothing survives in a loop. What carries a relation into a loop is a **loop invariant**: again "some linear expression is at most 0", attached to one loop, and saying that it holds at the start of every round. The program above carries one: `seen - 3 ≤ 0`. As with reasons, **the front end finds invariants and Chitin only checks them**; they sit at the end of the package, after the reasons. Three things are checked:

1. **It holds on entering the loop.** The loop variable in the expression is replaced by the start (the `a` of `for i in a..b`), and the reason it carries (which relations, times how much) must add up from the relations known before the loop.
2. **It still holds after a round.** The loop variable has grown by 1; for every other variable in the expression, add up how far all the `x += d` and `x -= d` of this round can push it (each statement by the most times it can execute in one round, multiplied by the rounds of any loop nested inside), and take the worse end of each; how far a direct assignment (`x = …`) pushes cannot be said. Only if the expression cannot have grown does the invariant stand.
3. **It still holds after an assignment.** `seen += 1` does not get past point 2: it pushes `seen - 3` up. Such an assignment may carry a reason of its own, which says "after this statement the invariant holds": `seen` in the expression is replaced by `seen + 1` (for a direct assignment, by the expression assigned), and the reason must add up from the relations known just before the statement; here that is `if seen < 3`. An assignment with such a reason is left out of point 2.

While an invariant is in force it is used like any other relation. In the loop body it is in force from the start of every round; after the loop it is still in force (with the loop variable, if it has one, replaced by the end `b`, provided `a` can be seen not to exceed `b`). When a variable it mentions is assigned it is no longer in force; if that statement carries a reason as in point 3, it is in force again from there. **Across a branch it is looked at arm by arm**: it is in force after an `if` or a `match` only if it is in force at the end of every arm (an arm that leaves with `return`, `continue` or `break` does not count). The right-hand side of `a && b` and `a || b` is an arm as well, the other arm being "not entered". A nested loop is different: an invariant touched inside it is not in force after it (see below).

```rust
let mut first = 0;
let mut seen = false;
for i in 0..lines.len() {
    let line = lines[i].trim();
    if !line.starts_with("PermitRootLogin ") { continue; }
    if !seen { first = i; seen = true; continue; }
    if value(line) != value(lines[first].trim()) { … }      // first <= i, i < lines.len()
}
```

The invariant here is `first - i ≤ 0`: on entry it is `0 - 0`; after `first = i` it is `i - i`; a round adds 1 to `i`, which can only make the expression smaller. The index in `lines[first]` rests on it and on `i <= lines.len() - 1`. Before this, "remember which line the last one was on and go back for it" did not pass, and the text of that line had to be kept in a second variable.

- **An invariant is not taken on trust**, any more than a reason is: the checking side records relations itself and computes itself how far each variable can move in a round; the invariant only tells it "try this one". A wrong one means the program does not pass; it cannot produce a false bound.
- **Every one that is carried must be used**: one that no reason and no other invariant uses, a duplicate, one out of order, one attached to something that is not a loop, and the whole program is rejected. An invariant used only by the reasons that keep it across assignments does not count as used. A program carries at most 1,024.
- **The range of a mutable integer does not rest on invariants**: it is computed as under "a mutable integer variable" below. An invariant is used as a relation, only where ranges do not suffice.
- **A program that passes without this is what it was**: its package is byte for byte the same and its steps are unchanged.

What cannot be done, and how to rewrite:

- An invariant can only be a linear expression that is at most 0. "`x` is even" or "one of `a` and `b` is 0" cannot be said.
- **It does not know which path was taken.** Every arm is looked at on its own: `if a { n += 1; }` followed later by `if a { n -= 1; }`, and the checker does not know the two `a` are the same. Put both into one `if`.
- **A relation that holds again only in the next round cannot be said.** `next = i + 1` at the end of a round, and `next` used as an index at the start of the following one: "`next` is not greater than `i`" is false at the end of this round and true only once `i` has grown. Use first, then write `next = i`.
- An invariant of an outer loop whose variables are changed in an inner loop is not in force after the inner loop (which may have run no rounds, or many). The inner loop needs an invariant of its own, and the front end looks for one.
- If the condition on a `match` arm contains an assignment (a condition written as a block), every invariant touched in that `match` is out of force after it.
- Invariants are guessed from the conditions next to assignments and from what is known on entering the loop, for a few rounds and no longer. Not finding one does not mean there is none: the diagnostic is the same sentence as with ranges alone.

**The length of a buffer** (S24). How many members a buffer has now is a number that changes, and its range says no more than "0 to N". So three things (not full when adding, the index taken is inside, the index changed is inside) are never seen from ranges; all rest on relations and carry a reason each. In the expressions of relations a buffer variable stands for its length **now**; a program that uses buffers always counts mutable variables in its relations (the mark described above is always set).

- **Two relations are recorded at the declaration**: the length is at most 0, and the length is at least 0.
- **`xs.push(v)` is "the length plus 1", and the recorded relations move with it instead of lapsing.** This is where it differs from a mutable integer: after `x += 1` nothing is recorded about `x`. Every relation that mentions `xs` has its constant shifted by the coefficient of `xs` and goes on holding. So after a declaration followed by two additions one after the other, the checker knows the length is exactly 2: `xs[1]` passes, `xs[2]` does not. After `let n = xs.len(); xs.push(v);`, `xs[n]` is the one just added.
- **Conditions are recorded as usual.** `if xs.len() < 4096 { xs.push(v); }`, `if xs.len() >= 4096 { return …; }`, `if i >= 0 && i < xs.len() { xs[i] = v; }` and `if xs.len() + 1 < 4096 { xs.push(a); xs.push(b); }` all pass this way. `!=` is not recorded, here as elsewhere: `if xs.len() != 4096 { xs.push(v); }` does not pass.
- **Lending it to a function once counts as "some more members, how many is not known"** (S26). Of the recorded relations, those in which the length has a negative coefficient ("at least so many", "some index is less than the length") go on holding, and those in which it is positive ("no more than so many") lapse; only "no more than the most it can hold" need not be recorded, since the range says so already.
- **After a branch, the weakest of the arms is taken.** The arms may add different numbers of members: if one adds two and the other one, what is known afterwards is "at least one more, at most two more". If one arm adds and the other does not, "at least how many" is as if nothing had been added.
- **Entering a loop.** For a buffer the loop body adds to, the relations that mention it lapse before the loop, as for a variable the body assigns; to carry one in takes a loop invariant (above). To an invariant, `push` is an assignment that adds 1 to the length: where the coefficient of the length is negative ("at least so many", "some index is less than the length"), more members only make it truer; where it is positive ("at most so many"), it depends on how many are added in a round and how far the loop variable moves, or else a further reason shows it still holds after that statement, usually resting on that very `if xs.len() < N`. Changing a member (`xs[i] = v`) leaves the length alone and disturbs no relation.
- The interpreter compares once more before adding, taking and changing (the second line); so do the generated Rust and the machine code. If this layer were ever wrong, the outcome is no result, not a write outside the buffer.

```rust
let mut squares: [Int; max 8] = [];
for i in 0..8 {
    squares.push(i * i);        // invariant: length - i ≤ 0. i is at most 7, so the length is at most 7 here: not full
}
```

What cannot be done, and what to write instead:

- **After filling by counting rounds, the checker knows "at most so many", not "exactly so many".** After the loop above `squares[0]` does not pass: an invariant like "the length is not less than `i`" has a positive coefficient on the loop variable, which is not allowed (point 1 above). Test the length before taking: `if squares.len() > 0 { … squares[0] … }`.
- **Inside `for i in 0..xs.len()`, if the body also adds to `xs`, `xs[i]` does not pass**: the number of rounds is the length on entering the loop, the length changes inside, and the relation "`i` is less than the length" no longer counts. Put the length in a variable first (`let n = xs.len(); for i in 0..n { … xs[i] … }`) and the checker finds the invariant "the length is not less than `n`"; or compare on the spot in the body: `if i >= xs.len() { break; }`.
- **A number taken out carries no relations.** What range it is in and how it stands to the length both have to be said again on the spot (4.1).
- After a branch the lower bound is the weakest: if only one arm added, the length has to be tested before taking.

### 4.4 Budget (implemented)

**What a step is.** The price table is in `wye-core/src/cost.rs`. The front end uses it for the worst case, the interpreter counts with it while executing, and Chitin checks with it again: one table.

| What | Price |
|---|---|
| Evaluating an expression node, executing a statement, one round of a loop, trying a pattern node | 1 step each (a block itself is free) |
| Scanning text: `Str` methods (except `is_empty`, `len` and `substr`), `==` `!=` on two texts, matching a value against a string pattern, `.nth()` on a sequence of cut pieces | Plus 1 step per 64 bytes, rounded up |
| `.collect(max: N)` | Plus one scan of that text (as in the row above), and 1 step per member collected |
| `fs::read` | Plus 1 step per 64 bytes read in |
| `for` over a sequence of cut pieces stored in a variable (as opposed to writing `.lines()` / `.split()` directly) | Plus one more scan of that text, 1 step per 64 bytes |
| The eight functions that touch the system (`fs::read` `fs::read_dir` `fs::exists` `fs::mode` `host::listeners` `host::procs`, and `fs::tighten` and `fs::demote` in a fix) | Plus 64 steps per call |
| `fs::read_dir` | Plus 64 steps per file in the directory (worst case 256 files), and 1 step per 64 bytes read in |

"Node" means a node of the core representation (what `wye check --core` prints). Making a value of a type of your own, taking a member and matching a case (S23) are one node and 1 step each, and scan no text. Buffers (S24) are charged from the same table: the declaration is a `let` (the statement, the empty array, the variable name: 3 steps); `xs.push(value);` is 1 step for the statement plus computing the value; `xs[i] = value;` is 1 step for the statement plus computing the index and the value; taking a member is 1 step plus computing the index; asking the length is 2 steps (the call, the variable name). How wide a member is and how many are already in make no difference to the steps. So a step is either one action of the interpreter or scanning 64 bytes, and the step count is roughly proportional to real time.

**How long a step is** (measured on a 4-core cloud server; rerun with `cargo test --release -p chitin-run --test speed -- --ignored --nocapture`): an empty loop 4 ns, ordinary operations 22 ns, scanning a configuration file line by line around 60 ns. The most expensive step among the patterns that keep growing with the step count is 90 ns. So **twenty million steps is about 2 seconds at worst**. Repairing invalid bytes while reading a file costs more (up to 0.7 µs per 64 bytes), but the number of bytes read is governed separately by `budget bytes`: reading a full 1 MB is ten-odd milliseconds. The speed of the disk itself is not in the step count.

**How the worst case is computed.** Every branch is assumed to be taken: of the bodies of `if` / `else` and of `match` arms the most expensive is taken, and the condition and every arm's pattern are all counted; both sides of `&&` and `||` are counted; every loop is assumed to run all its rounds. The result is an upper bound, not an estimate. Actual cost is usually far lower.

**A function without a contract is measured where it is called.** The same goes for one brought in from a module; a module has no budget. Such a function has no separate account. At each call, the body is walked with the arguments of that call: their ranges, and which text they were cut from. A call costs 1 step, plus computing the arguments, plus the worst case of the body for this call.

- The same function may pass at one call and fail at another, and that is as intended: a function that divides by a parameter is rejected only if some call may hand it 0. The diagnostic points at the line inside the function where it goes wrong and also says which call it was (`via` in `--json`).
- The range of a number a function returns is the union over its exits (the final value and every `return`).
- Text a function returns remembers where it was cut from, including a piece returned out of a loop: the piece `field(line, 1)` above hands back is accounted against `line`. So "line-by-line processing is linear" below still holds across functions. This rule was added while writing the first example with functions; without it that example came out at 260 billion steps.

**A function with a contract is measured once.** Its body is walked against the contract: integer parameters start from the range written in `requires`, text parameters are at most their `max` long, and text held in a mutable variable inside the function is taken to be as long as the longest of the `max`es on its parameters and the literals written in it and in the functions it calls (a function cannot touch the system, so those are the only two places its text can come from). Three things are computed and kept: the part of the account that does not depend on the arguments; how much each additional byte of each `Str` parameter costs; and the value handed back, meaning the range of a number, or which parameter a text was cut from. `ensures` is checked at this point; the relations written in `requires` are known in the body from its first line (4.3). At a call the body is not entered again:

- first the arguments are checked against the contract: the range of a number has to lie within `requires`, and a text can be at most `max` long. If not, the call is rejected, and the diagnostic points at that argument, with no "line inside the function". Where the contract requires a relation, it must be shown that the arguments of this call meet it: if the numbers alone show it, nothing more is needed; if it takes the known relations, a reason is carried; if neither works the call is rejected, and the diagnostic points at the call;
- then the kept account is charged: 1 step for the call, the arguments as usual, the part that does not depend on the arguments, and "the length of the text given this time × the cost per byte". If the text given was cut from some other text, this is charged against that text, so "line-by-line processing is linear" below holds across a function with a contract too;
- the value handed back is used as kept: a text cut from a parameter counts as cut from the piece given this time, and is no longer than it. Where the contract relates the result to the parameters and the result goes straight into a `let`, that relation is known from there on.

What differs from the above:

- the worst case in numbers follows `requires`, not what is given this time. In a function with `requires n >= 0 && n <= 10` that loops `n` times, `count(3)` and `count(10)` cost the same;
- the range of the number handed back is likewise fixed once from `requires` and is not narrowed by the arguments of one call. For the caller to know more, write the relation between the result and the parameters in `ensures`: with `ensures result >= lo && result <= hi`, when the `lo` and `hi` given at a call differ by at most 10, the number handed back differs from `lo` by at most 10 as well;
- a fault inside the function has no "which call": it does not depend on any call. One function can no longer pass at one call and fail at another; what can fail is the arguments;
- a function without a contract called from inside one with a contract is still walked with the arguments of that call; one with a contract is looked up.

For a function that is linear in its text (one scan, one cut), the number is the same with or without the contract: strip the contracts from the two functions in `examples/15` and the worst case does not change by a step. The "steps per call at most" printed by `wye check` on a module is computed with every text parameter filled to its `max`.

**A function that calls itself is counted as "the most times × the worst case of one run"** (S25). The body is checked once by itself with every text filled to its `max`, which gives the worst case of one run. The place where it calls itself costs only the arguments, 1 step for the call and computing the value after `else`: the run it leads to is already in "the most times". A call from outside costs 1 step, plus the arguments, plus N × the worst case of one run. That number does not follow the length of the text given this time.

The method is right, and loose: it takes every run to go down the most expensive path of the body to the end, while in a real execution only the outermost few runs go on for long. The worst case of `examples/probes/calc.wye` is 11,958,808 steps (256 runs of some forty-six thousand each); the most expensive expression we tried took fewer than thirty-five thousand, over three hundred times less. Setting `calls` close to what is needed, and keeping loops with many rounds out of the body, both bring it down. Arrays and buffers in such a function are multiplied by the number of levels: every level has its own.

**An axiom is counted as the number it states** (S16, 4.9). One call of an axiom: 1 step, plus computing the arguments, plus the `budget steps N` it wrote for itself, whatever the length of the text handed to it. That number is taken on trust: what the outside code really spends the checking side cannot compute and the executing side cannot count. The range of the number handed back is what `ensures` says; with no `ensures` it can be any number. Text handed back (S17) is at most the `max` written after the return type: the checking side cannot say which text it was cut from, so scanning or cutting it is charged at that length, once for every scan, and is not spread over any other text; "the longest text in the program" (which text in a mutable variable is counted as) takes this number into account as well.

**Line-by-line processing is linear.** A 256K file has at most 256K plus one lines, and any one line may be 256K long, but all the lines together are only 256K. Computed as "number of lines × longest line", the program in section 2 would cost billions of steps and no budget could admit it. So the account keeps "the length of the text in this variable" symbolic and does not turn it into a number until after the loop: **the pieces the rounds receive add up to no more than the whole text.** Cutting each line again by spaces (a loop in a loop) is still linear. A genuinely quadratic program, one that cuts the whole file again from the start for every line, also comes out quadratic; it cannot be disguised.

**Walking an array is not shared out.** An array remembers only how long its longest member can be, not what its members add up to: in `for part in parts { part.trim() }` every round is charged for the longest member, "count × longest". The count is at most 256, so the cost is bounded; but to go through pieces one by one, do not collect them, write `for part in line.split(…)`, which is linear. `xs.len()`, an index, and `for` over an array do not scan text themselves.

**Going byte by byte is not shared out either.** `text.len()`, `text[i]` and `substr` cost 1 step each and do not scan text (`substr` looks at one byte at each end, to see whether it falls inside a character). But the number of rounds of `for i in 0..line.len()` is "the greatest number of bytes `line` can have", a plain number that is not entered against any text: written inside `for line in text.lines()` it comes to "lines × the longest a line can be", which is quadratic. So pin the length before walking (after `if name.len() > 32 { … }` it is at most 32 rounds) and give the number of lines a bound as well (collect them into an array, at most 256); `examples/20` is written this way, and a 64K file comes to 680 thousand steps. Looking at a fixed few bytes of every line (`line[0]`) is not affected.

The piece `substr` cuts out: when the count asked for can be shown to be less than the text it is cut from, the piece is at most that count long and is no longer entered against the original (two pieces may overlap, so they cannot be shared out); when it cannot, the piece counts as part of the original, as with `trim()`. Pinning a length changes the number of rounds and what an index may be; it does not change the cost of scanning: scanning a piece is still charged to the text it was cut from.

The account for the program in section 2 (m is `max:`; 64 grains make a step):

```
read the file     74 steps + m grains     statement, call, two arguments, touching the system 64, pattern 2, 4 in the else; 1 grain per byte read
text.lines()       3 steps + m grains     for, call, variable; one scan of the text
each round      1366 grains               18 nodes, three scans each costing 63 extra grains, plus the 22 + 3 bytes of the two literals
each byte of each line  3 grains          trim, starts_with, ends_with each scan it once
final finding      1 step

At most m + 1 rounds, and the lines add up to at most m bytes:
    (6484 + 1371 × m) grains      for m = 256K that is 359,405,908 grains, or 5,615,718 steps
```

That number describes the worst file: 256K of newlines. A real `sshd_config` is a few thousand bytes and a hundred-odd lines and needs a few thousand steps. To lower the bound, lower `max:` (`max: 64K` gives 1.4 million steps).

**Memory.** `budget bytes` governs two things: file content read in, and arrays. File content is the `max:` of every `fs::read` and `fs::read_dir` added up, multiplied by the rounds when written inside a loop. The `max:` of `fs::read_dir` is the total for the whole directory, not per file; so walking a directory file by file and line by line is still linear. After `max:` there can only be a literal number greater than 0. The listener and process tables are collected by the node each round and are not charged to any one check; the interpreter's own fixed overhead is not counted either.

**The memory of arrays** is computed from types, not from how many members actually arrive: "the most members × the width of one member".

| Member type | Width |
|---|---|
| `Str` | 16 bytes: it is a view into the content that was read in; the content itself has been counted already and is not counted again |
| `Int`, `Bool`, `FsError` | 8 |
| `Option<T>` | the width of `T` plus 8 |
| `Result<T, E>` | the wider of the two plus 8 |
| tuple | the sum of its members |
| a type of your own (S23) | the sum of its members (of the widest case when there is more than one), plus 8 |

**The memory of buffers** (S24) is the same account: "the most members × the width of one member", once per declaration. It is counted as full however many are in, and not multiplied by the rounds when written inside a loop. Lending one to a function adds nothing: it is the same buffer. One supplied to a probe from outside (S26) is entered like any other. `[Str; max 4096]` is 65,536 bytes; the width of a `Byte` is 1, so `[Byte; max 1M]` is 1,048,576 bytes; one whose member is a `struct` of four members (three numbers and a text), at most 256 of them, is 256 × 48 = 12,288 bytes. The `[]` that declares it holds nothing and is not counted again.

The account errs on the high side: **every variable that holds an array counts once, and every expression that hands back an array (other than one that merely reads a variable) counts once more**. `let Some(parts) = line.split(":").collect(max: 7)` is two: the expression `collect(…)` is 7 × 16 = 112 bytes and the variable `parts` another 112, 224 in all. Inside a loop it is not multiplied by the rounds: when the next round gets a new array, nothing uses the previous one any more. This is a number for the account, not the bytes the interpreter really occupies (one of its values is larger than the width here by a fixed factor; see `TRUSTED_BASE.en.md`).

**It must be written in the contract.** Every check writes `budget steps` and `total`; a check that reads files or uses arrays also writes `bytes` (the same for probes: one that uses arrays or buffers must write it, one that does not may not, 4.7). A budget cannot be smaller than the computed worst case; it may be larger (how much larger is for policy to cap). When it is missing, the diagnostic gives the number to write:

```
错误：契约里没有写步数预算
   = 提示：这项检查最坏要 5,615,718 步。在契约里加上：budget steps 5_615_718
```

("Error: the contract has no step budget. Hint: this check needs 5,615,718 steps at worst. Add to the contract: budget steps 5_615_718")

Why the front end does not fill the number in by itself: the contract is what a person signs, and at signing time the maximum cost of the check has to be visible; and policy looks only at the contract, so a budget that is not in the contract cannot be capped by policy.

**The verified card** (`wye check --card`). The card from the permission layer ends with "Declared limits (not verified yet)". After all four layers pass, that section becomes:

```
Limits (verified: not exceeded even in the worst case)
  Steps: worst case 5,615,718, budget 6,000,000
  Memory: reads in at most 256 KB of file content, budget 256 KB
  Always terminates: every loop is bounded; no division by zero, no arithmetic overflow
```

For a check that uses arrays the memory line gives the two parts separately ("reads in at most 64 KB of file content, arrays take at most 224 bytes, budget 65 KB"), and the last line also says "no index out of range"; a program that only takes bytes of text and has no array (S22) gets that sentence as well.

**The core representation carries no bounds, only reasons.** The original idea was for the front end to write bounds and step counts into the core representation as conclusions for Chitin to verify. What we do instead: the bounds are computed in one pass over the program's structure, and Chitin recomputes them the same way. That is simpler than checking conclusions supplied by the front end. The `budget` in the contract is the conclusion. One thing cannot be recomputed: where a bound rests on relations between variables, "which relations, times how much" has to be found (4.3), finding is a search, and Chitin does not search. That one thing the front end finds and sends along. What is sent is still not a conclusion: the bound is computed by Chitin itself, and the reason only tells it where to look; given a wrong reason it fails to compute a bound, it does not compute a wrong one. (The core representation later gained versions 1, 2, 3 and 4: the function table, contracts on functions, then reasons and relations in contracts, then arrays. The same holds for those contracts: the package carries the contract, not "the account computed from the contract"; Chitin recomputes that account itself.)

**Stopped again at run time.** The interpreter counts with the same price table while executing and stops when the budget is reached, reporting "cannot check". So even if this layer is wrong (a bound that is too low), the consequence is a check being cut off on a node, not a runaway.

**Compared against real execution.** Two million random programs, each with three sets of deliberately nasty files (all newlines, all separators, not UTF-8, exactly at `max:`), 5.4 million real executions in total: none used more steps or read more bytes than the computed bound, and 120 thousand used exactly the bound. So the bound is not only correct; on those programs it is tight. The program in section 2, fed the nastiest file, needs 3,153,994 steps, 56% of the bound. In these tests the budget is set exactly to the bound, so an interpreter that spent one step too many would stop and be noticed. After directory listing was added the run was repeated: two million programs, 4.8 million executions, same result. After functions were added it was repeated again: two million programs, 930 thousand of them with functions, 4.69 million executions, same result. And once more after contracts on functions: two million programs, 360 thousand of the 1.8 million admitted ones having a function with a contract, 4.45 million executions, same result. And again after relations between variables: two million programs, 540 thousand of the 1.52 million admitted ones carrying reasons, 3.85 million executions, same result. And once more after arrays: two million programs, 990 thousand of the 1.44 million admitted ones using arrays, 3.75 million executions, same result. And again after fixes: two million programs, 170 thousand of the 1.44 million admitted ones being fixes, 3.75 million executions (240 thousand of them executions of fixes), same result. And once more after generics and axioms: two million programs, 860 thousand of the 1.4 million admitted ones with functions (some of the random functions are generic), 3.64 million executions, same result. And again after loop invariants: two million programs, 160 thousand of the 1.24 million admitted ones with relations that count mutable variables (140 thousand of them carrying loop invariants), 3.25 million executions, same result. And again after looking at text byte by byte (S22): two million programs, 660 thousand of the 1.11 million admitted ones looking at text byte by byte, 2.98 million executions, same result. And once each after a program's own types (S23), after buffers (S24) and after functions that call themselves (S25): two million programs, 640 thousand of the 1.11 million admitted ones defining types of their own, 3.02 million executions, same result. Buffers and functions that call themselves exist only in probes, so none of these two million programs has either; they are in the other two million, the random probes (see the end of this document).

**What the interpreter does accordingly** (continuing the list at the end of 4.2):

- counts by the price table and stops at the budget in the contract, reporting "cannot check"; before a read it checks that the remaining steps suffice to read the full amount, and does not read otherwise;
- all text scans are linear; cut lines and pieces are read-only views of the original and are not copied;
- when the listener table has more than 1,024 entries (not counting honeypot ports) or the process table more than 4,096, a check that uses it ends as "cannot check". It is **never silently truncated** (after truncation, "no problem found" could be false). A table is fetched once per check, so the check sees the same one throughout;
- names in the listener and process tables are cut to 64 bytes on a character boundary; `fs::mode` gives only the low 12 bits;
- arithmetic still uses checked operations: if this layer is ever wrong, the outcome is "cannot check", not a number that silently wrapped around;
- the same for an index: it is compared before a member is taken, and out of range is "cannot check"; a byte of a text is compared before it is taken as well. The memory of arrays is entered in the account in one sum before execution starts, and execution does not start if the budget does not cover it.
- buffers (S24): before adding it checks that the buffer is not full, and before taking or changing it compares the index with the length now; if either is wrong it stops with no result. Where the members are bytes, the number is looked at once more before it goes in, to see that it lies between 0 and 255 (S26). A buffer lent to a function is the same place, not a copy. Their memory is entered with that of arrays, in one sum before the start; the room actually taken grows with use and never exceeds the most the buffer can hold.

### 4.5 Standard library

This is all of it. `stdlib.rs` in `wye-core` is the only table: type checking, Chitin and the interpreter all look names up there. A name that is not in the table cannot be written in a program. So "can it use the network, can it run a command" does not depend on reviewing each program; it depends on there being no such function in this table (a unit test pins the names). Only two change the system, `fs::tighten` and `fs::demote`, usable only in a fix (another test pins this: they are the only functions that act; and one more pins that receipts come only from these two and are taken only by `Outcome::done`, `Outcome::reverted` and `.with`). Each call costs 1 step; those that touch the system cost 64 more; `Str` methods other than `is_empty`, `len` and `substr` scan text and are charged per byte (4.4). Taking one byte of a text is written as an index (`text[i]`, 4.1) and is not in this table; `push` and changing a member of a buffer are statements (S24, 4.1) and are not in it either.

| Name | Type |
|---|---|
| `fs::read(path, max: N)` | `Result<Str, FsError>`. Reads at most N bytes; `max` must be written with its name. The path must be a string literal (4.2); likewise for the next three |
| `fs::read_dir(dir/, max: N)` | `Result<Seq<(Str, Result<Str, FsError>)>, FsError>`. One entry per file in the directory: its name, and its content (or why it could not be read). At most N bytes over all files together |
| `fs::exists(path)` | `Bool` |
| `fs::mode(path)` | `Result<Int, FsError>`, the mode bits |
| `host::listeners()` | `Seq<Listener>`; each has fields `.port: Int`, `.process: Str` and method `.loopback() -> Bool`. The node's own honeypot ports are not in it (4.2) |
| `host::procs()` | `Seq<Proc>`; each has fields `.name: Str`, `.pid: Int` |
| `Finding::pass()` / `hit("…")` / `skipped("…")` | `Finding`: nothing found / hit / cannot check. The message must be a string literal (4.2) |
| `Str` methods | `lines() -> Seq<Str>`, `split(sep) -> Seq<Str>`, `trim() -> Str`, `starts_with` / `ends_with` / `contains` / `eq_ignore_case` / `is_empty` `-> Bool`, `split_once(sep) -> Option<(Str, Str)>`, `strip_prefix(p) -> Option<Str>`, `parse_int() -> Option<Int>`; byte by byte: `len() -> Int`, `substr(start, len) -> Option<Str>` |
| `Seq<T>` methods | `nth(n) -> Option<T>`, `collect(max: N) -> Option<[T; max N]>` |
| Array `[T; max N]` methods | `len() -> Int`. The `len()` of a buffer (S24) is the same one: how many members it has now |
| `fs::tighten(path)` (S15, only in a `fix`) | `Result<Option<Change>, FsError>`. Removes "writable by others" from this file: `Ok(Some(receipt))` just removed, `Ok(None)` was not there, `Err` could not change it (4.8) |
| `fs::demote(path)` (S18, only in a `fix`) | `Result<Option<Change>, FsError>`. Removes the SUID and SGID bits from this file: `Ok(Some(receipt))` just removed, `Ok(None)` were not there, `Err` could not change it (4.8) |
| `Outcome::done(receipt, "…")` / `reverted(receipt, "…")` (only in a `fix`) | `Outcome`: changed / could not change, put back. Neither can be written without a receipt. Changes stay only on `done` |
| `Outcome::nothing("…")` / `failed("…")` (only in a `fix`) | `Outcome`: nothing to change / could not change. They take no receipt, so they cannot be used while a receipt is held |
| `a.with(b)` (S18, `a` and `b` both receipts) | `Change`: two receipts joined into one |

Details (all tested in `crates/chitin-run/tests/run.rs`):

- `lines()`: cuts at `\n` and removes a trailing `\r` with it; nothing after the last newline is not a line; empty text has zero lines.
- `split(sep)`: empty text gives one empty piece; `split("")` does not cut and gives the whole text as one item.
- `trim()` removes all Unicode white space at both ends (including the full-width space); `eq_ignore_case` ignores case for ASCII letters only.
- `parse_int()`: one optional sign; a space, an underscore, `0x`, or a value that does not fit gives `None`. `.nth()` with a negative argument gives `None`.
- `collect(max: N)`: exactly N items give `Some`, N + 1 give `None` (counting stops at item N + 1 and the rest is not looked at); no items at all give an array with no members. Members have to be data, so the listener and process tables cannot be collected; `max` must be written with its name, as a literal number from 1 to 256.
- `len()` of a text: the number of bytes, not of characters. `"一二".len()` is 6; each byte of a file that is not UTF-8 has been replaced by one `?` (see below) and counts as one.
- `substr(start, len)`: `"一二".substr(0, 3)` is `Some("一")` and `substr(0, 2)` is `None` (it ends inside a character); a negative `start` or `len`, or `start + len` beyond the number of bytes, gives `None`; `len` of 0 with `start` inside the text (or exactly at its end) gives an empty text.
- `text[i]`: the value of the byte, 0 to 255. A non-ASCII character is several bytes in a row, none below 128.
- `/` rounds toward zero; the sign of `%` follows the dividend.
- Bytes in a file that are not UTF-8 are each replaced by one `?`: the length is unchanged and the text around them can still be searched.
- `fs::read`: a file longer than `max:` is `TooBig`; never a partial read. The size the file reports is not consulted; one extra byte is actually read to decide.
- `fs::read_dir`: gives file names without the directory in front; a missing directory is `NotFound`, an empty one is zero entries. Non-UTF-8 bytes in file names are replaced by `?` too.
- `fs::tighten` (its details are tested in `crates/chitin-run/tests/fix.rs` and `src/linux.rs`): removes only `0o002` from the mode bits and leaves the others as they are; a symbolic link (one in the middle of the path counts too), a directory or a pipe is `NotFile`; a missing file is `NotFound`; a refusal by the system is `Denied`.
- `fs::demote`: removes only `0o6000` from the mode bits (SUID is `0o4000`, SGID is `0o2000`), whichever of the two are there, and leaves the others as they are; otherwise like `fs::tighten`.

### 4.6 The package (implemented)

`wye build program.wye -o package` encodes the core representation into bytes (`wye-core/src/pack.rs`); that is what a node receives. The packages of the 21 examples are between 161 and 1,643 bytes.

- It starts with `WYE` and a version number. Numbers are variable-length; functions, variants, fields and operators are stored by name (adding an entry to the table cannot make an old package read wrongly); every expression carries its type.
- **No source positions and no variable names**: Chitin and the interpreter do not need them.
- **A program has exactly one encoding.** Surplus bytes, or a number written longer than necessary, are rejected on reading. So the bytes that were signed are the program that runs.
- **There are two versions.** A program without functions is version 0, byte for byte what it was before functions existed. A program with functions is version 1, with a function table after the variable table. The function table of a version 1 package cannot be empty, and a version 0 package cannot contain a call to a function, so there is still one encoding per program. An older checker that knows only version 0 rejects a version 1 package outright, so a system that uses Wye must upgrade all its nodes before sending programs with functions.
- **A program with a contract on a function is version 2**: each function in the function table gains a contract section (a single 0 when it has none). A version 2 package must have at least one function that really has a contract; if none does, it has to be written as version 1, so there is still one encoding per program. A program without contracts on functions packs to exactly the bytes it did before; a checker that does not know version 2 rejects the package outright, and the order of upgrading is as above.
- **A program that carries reasons is version 3**: every contract in the function table is followed by two tables of relations, and the package ends with a table of reasons, in ascending order of "which expression, what it shows", with no duplicates. A version 3 package must have at least one reason, or one contract that states a relation; with neither it has to be written as whichever of versions 0, 1 and 2 it should be, so there is still one encoding per program. A program without functions can be version 3. A program that needs no relations packs to exactly the bytes it did before; a checker that does not know version 3 rejects the package outright, and the order of upgrading is as above.
- **A program that uses arrays is version 4**: the format is that of version 3 with one more type (the array), two more expressions (an array written out, an index) and one more kind of reason (an index). A version 4 package must contain at least one array type; without one it has to be written as whichever earlier version it should be. Its table of reasons may be empty. `collect` and `len` can only appear in version 4. A program without arrays packs to exactly the bytes it did before; a checker that does not know version 4 rejects the package outright, and the order of upgrading is as above.
- **A fix is version 6** (it was version 5 in S15; S18 changed it): the format is that of version 4 with two more tables in the contract after `stats` (`tightens`, `demotes`) and two more types (`Outcome`, `Change`). A version 6 package is a fix and has at least one action in its contract; `fs::tighten`, `fs::demote`, `Outcome::…` and receipts can only appear in version 6, and the contract of any other version has nowhere to write an action, so what is read out of a check's package cannot act. Checks and probes pack to exactly the bytes they did before. Version 5 is no longer accepted by anything: its action handed back a boolean and its conclusions carried no receipt, which is a different thing from today's; a checker that does not know version 6 rejects the whole package.
- **A program whose relations count mutable variables is version 7, and such a fix is version 8** (S19, "numbers that change inside a loop" in 4.3): the format is that of version 4 (version 6 for a fix) with a table of invariants after the table of reasons, ordered by "which loop, the terms, the constant" with no duplicates, and one more kind of reason (the n-th invariant still holds after this assignment), which can only appear in these two versions. The table of invariants may be empty; the table of reasons may not, because with no reason at all counting mutable variables makes no difference, and such a program has only the one encoding that does not count them. A program that passes without this packs to exactly the bytes it did before; a checker that does not know versions 7 and 8 rejects the whole package, and the order of upgrading is as above.
- **A program that looks at text byte by byte is version 9, and such a fix is version 10** (S22): one more byte follows the version number, with one bit per feature: the lowest bit says "relations count mutable variables", the next says "looks at text byte by byte". The rest is as in versions 7 and 8 (the table of invariants is there only when the lowest bit is 1); what is new is that an index may stand after a `Str` variable and that `Str` has `len` and `substr`, and these three can only appear in these two versions. In S22 the second bit had to be 1; since S23 added a third bit (next item), at least one of those two has to be 1. A program that uses neither is still written in the version it had, byte for byte; a bit that is not known is rejected. It is still one program, one encoding. From here on a new feature adds a bit, not a version number. A checker that does not know versions 9 and 10 rejects the whole package, and the order of upgrading is as above.
- **A program that defines types of its own is version 9 as well, and such a fix is version 10**, with the third feature bit set (S23). After that byte comes a table of types: how many cases each type has and what types of value each case carries; another type of your own is mentioned by number, and only one placed earlier can be. There is also one more type (type number so-and-so), one more variant (case number so-and-so, used when making a value and in patterns) and one more way to take a member (member number so-and-so). The table cannot be empty and every type in it has to be used; a package whose third bit is 0 can contain none of these. It is still one program, one encoding. The names of types, variants and members are not in the package. A program that defines no types packs to the same bytes as before; a checker that knows only the first two bits rejects the whole package on seeing the third, and the order of upgrading is as above.
- **Functions that call themselves do not go into a package either** (S25). Like buffers, they are for probes only: the format has nowhere to write the depth and the number of calls, and the packing code makes no package from a program that has one. No version and no bit were added, and nodes need no upgrade.
- **Buffers do not go into a package** (S24), nor does lending one or writing into one supplied from outside (S26). Only probes can use them, and probes are not packed anyway; the format has neither of the two statements (adding one, changing one) nor the two kinds of reason about them. For a program with a buffer the packing code produces no package, as for one with an axiom. So buffers changed nothing in the format, added no version and no bit, and nodes need no upgrade.
- **There are no modules in a package**, and no function names. Imported functions are linked into the program before it is packed; what the package holds is a function table (version 1, or version 2 or 3 with contracts), the same as when the functions are written in the program's file. Modules changed nothing in the format and added no version.
- **Generics and axioms did not change the format either** (S16). A generic function has had its instances made, one per type used, before the program is packed, and what the package holds is ordinary functions; a type parameter cannot be written in the format, and no version was added. Axioms are for probes only and probes are not packed; the packing code makes no package from a program that has an axiom.
- At most 1 MB and at most 256 levels of nesting. The reader checks limits before allocating; any byte string fed to it is either read or reported as an error.
- Before writing the file, `wye build` has Chitin check the package it just made, and does not write it if Chitin's numbers differ from the front end's.
- The package carries no signature. Signing is the business of the system that uses it.

### 4.7 Probes (implemented)

Checks are sent to nodes and interpreted. There is another kind of code for which that does not fit: code a program of your own runs all day on text written by outsiders, such as making sense of one line of a log. If that code is wrong in one way, the whole program crashes; if it is wrong in another, it believes the attacker. `probe` is for that:

```
probe auth_line(line: Str max 4K) -> Option<Result<(Str, Str, Str), Str>>
    budget steps 120_000
    total
{ … }
```

- **Text in, data out, and it touches nothing else.** What it takes can only be `Str`, at most 8. The result can only be `Int`, `Bool`, `Str` and `Option`, `Result`, tuples and the probe's own types (S23) built from them. It cannot read files, see ports or processes, or produce a `Finding`, and its contract may not contain `reads`, `stats` or `sees`. `bytes` is written only by a probe that uses arrays or buffers, and then it is mandatory (4.4); a probe without either may not write it.
- **It can also write into buffers supplied from outside** (S26): `probe tokens(src: Str max 64K, out: &mut [Byte; max 1M]) -> Result<Int, LexError>`. The buffers come after the texts, at most 4 of them, and there must be at least one text. A buffer is always empty on entry: whatever it held when it was handed over, the probe cannot see. What it holds when the probe is done is what is handed out. Whether it was done, and how far, is for the returned value to say: with an `Err` what was already written is still there, and the program that uses the probe decides whether to use it; when there is no result at all (too long, `Broken`), the contents do not count. What is written is bytes, and the checker does not look at whether they make up UTF-8. The card has a line of its own for it: where it writes, what, and at most how many.
- **The maximum input length is part of the contract.** `max` is mandatory, from 1 byte to 1M. The worst-case step count is computed from it; longer input is not handed to the probe at all and is answered with "too long".
- **Parameters must be used too**, and cannot be modified. All other rules are exactly those for checks: the same four layers, and Chitin checks everything again from scratch.
- **Probes can use functions too**, bring them in from modules, give them contracts, rely on relations between variables, use arrays, look at text byte by byte, and define types of their own (S23), under the same rules as checks. **Buffers, functions that call themselves and lending a buffer exist only in probes** (S24–S26, 4.1): checks and fixes are sent to nodes and cannot use them. A type of its own can (`examples/probes/token_or_error.wye` hands back "a token, or why none could be cut"). Contracts do not show up in the generated Rust: they are for checking.
- **A probe can call code outside the program, but only as an axiom** (S16, 4.9): stating what it takes, what it guarantees and what a call is counted as, and listed separately on the card. Checks and fixes cannot.
- **Probes are not sent to nodes.** The package format has nowhere to put parameters or a return type, `wye build` refuses a probe, and what a node reads out of a package can only be a check or a fix. So probes add nothing to what a node has to trust.

**`wye rust probe.wye -o probe.rs` writes it as Rust** (`crates/wye-rust`), to be compiled into the program that uses it. It accepts only programs Chitin has admitted. The output is a single file that compiles on its own, with no dependencies and no `unsafe`. The translation is statement by statement with no optimisation, and is readable. Each probe is one function:

```rust
pub fn auth_line<'a>(line_0: &'a str) -> Result<Option<Result<(&'a str, &'a str, &'a str), &'a str>>, Refused>
```

Each function a probe defines becomes one private Rust function named "probe__function" (`fstab_line__field`), in the same file as the probe; one brought in from a module is named "probe__module__function". When several probes go into one file and two such names collide, nothing is written and the diagnostic asks for a rename.

A function that calls itself (S25) becomes two Rust functions: one that is called from outside and sets the counter, and one that is the body, with `__again` after its name and two more parameters, the depth of the level that called it and the counter. On entry the depth is compared first: outside the stated range, or not smaller than the level above, is `Broken`; with the counter at 0 the constant is handed back. It runs on Rust's own stack: the number of levels is fixed, but how much each takes is up to the Rust compiler, so no figure is given here.

Each type a probe defines (S23) becomes a public Rust type named "probe__Type", in the same file as the probe. That is the type of the result the using program gets, and members and variants keep the names they have in the source:

```rust
pub fn token_or_error<'a>(line_0: &'a str) -> Result<Result<(token_or_error__Token<'a>, &'a str), token_or_error__LexError>, Refused>

pub enum token_or_error__Kind { Name, Number, Quoted, Symbol }
pub struct token_or_error__Token<'a> { pub kind: token_or_error__Kind, pub text: &'a str }
pub enum token_or_error__LexError { Nothing, Unclosed(i64), NotAscii(i64) }
```

`Refused` has two cases: `TooLong` (input over `max`) and `Broken` (arithmetic went out of range, an index did, or something was added to a full buffer; Chitin has checked that this cannot happen, and if that check were ever wrong the outcome is no result, not a crash). An array becomes a `Vec`, and a member is taken not with Rust's indexing but with a small compare-then-take helper; so is a byte of a text. A buffer (S24) becomes a mutable `Vec`: before adding, the count is compared with the most written in its type, and before a member is changed the index is compared with the count now; if either is wrong the result is `Broken`. One lent to a function is written as a `&mut Vec`; with members of `Byte` it is a `Vec<u8>`, and a number that does not fit in a byte is `Broken` too. The function of a probe that writes into buffers supplied from outside (S26) has as many more `&mut Vec` parameters, and starts with a `clear()` of each; the capacity stays, so the program that uses it can go on using the same one:

```rust
pub fn tokens<'a>(src_0: &'a str, out_1: &mut Vec<u8>) -> Result<Result<i64, tokens__LexError>, Refused>
```

The generated code does not count steps: its loops are finite by construction and the worst case has already been computed.

Each instance of a generic function becomes one Rust function. An axiom gets no body: the generated code calls the outside function of the same name, compares what it hands back with its guarantee, and measures any text it hands back (4.9). This is the one case in which the generated file does not "compile on its own": the program that uses it has to supply those functions.

**Agreement is established by comparing with the interpreter**: for the same probe and the same text, the generated Rust is really compiled and run, the interpreter is run, and the results must be identical. Across 1,163 random and hand-written probes and 51,200 calls there was not one difference; four deliberate mutations of the generator were all caught. Repeated after functions were added (half of the random probes have functions): 1,113 probes, 49,560 calls, again no difference; two deliberate mutations of the line that emits a function call were both caught. Repeated once more after relations between variables: 911 probes, 41,480 calls, still no difference. And again after arrays (the random probes use arrays and indexing too): 875 probes, 40,040 calls, still none. And once more after looking at text byte by byte (S22; the random probes take bytes, ask for lengths and cut pieces too): 664 probes, 35,560 calls, no difference. And again after a program's own types (S23; the random probes define types of their own too): 638 probes, 35,240 calls, no difference. And once more after buffers (S24): 672 probes (282 of them using buffers), 37,680 calls, no difference. And again after functions that call themselves (S25): 597 probes (42 of them with such a function), 36,840 calls, no difference. And again after lending buffers and writing out (S26): 600 probes (64 with a function that takes a buffer, 148 writing into buffers supplied from outside), 41,280 calls, no difference. One thing about buffers cannot be shown by comparing: the generated code compares once more by itself before adding a member and before changing one, and a probe Chitin admits never reaches those two lines, so a separate test only pins down that they are really written out.

What a probe does not guarantee is the same as for a check: **it does not guarantee that it reads the text correctly.** It guarantees that whatever text is fed in, it will not crash, its steps are bounded, and it cannot reach anything else.

A probe has a second way out: straight to machine code, without going through Rust (S20, 4.10); probes that use axioms can take it too (S21).

### 4.8 Fixes (S15, S18, implemented)

A check looks and changes nothing. What it finds has to be fixed by someone, and that step used to lie outside the language: a piece of code written into some program, or a command typed by a person. `fix` brings the two simplest kinds of it inside: **a program that acts, with the actions it can take written in its contract as well, and with every change it makes accounted for.**

`examples/fixes/crontab_world_writable.wye` (messages translated here; the file itself is in Chinese):

```rust
fix crontab_world_writable() -> Outcome
    stats    "/etc/crontab"
    tightens "/etc/crontab"
    budget steps 200
    total
{
    let mode = match fs::mode("/etc/crontab") {
        Ok(mode) => mode,
        Err(FsError::NotFound) => return Outcome::nothing("there is no /etc/crontab"),
        Err(_) => return Outcome::failed("cannot see the mode of /etc/crontab"),
    };
    // The last octal digit of the mode is for other users; 2 in it is "may write".
    if mode & 0o002 == 0 {
        return Outcome::nothing("/etc/crontab is already not writable by others");
    }
    match fs::tighten("/etc/crontab") {
        Ok(Some(change)) => Outcome::done(change, "/etc/crontab is no longer writable by others"),
        Ok(None) => Outcome::nothing("/etc/crontab is already not writable by others"),
        Err(_) => Outcome::failed("cannot change the mode of /etc/crontab"),
    }
}
```

**There are two actions.** Both touch only the mode bits of one regular file, never its content, and both can only tighten, never loosen:

- `fs::tighten("path")` (S15) removes the "writable by others" bit. It was chosen as the first because it is small: the state before is a single number, and putting it back is deterministic.
- `fs::demote("path")` (S18) removes the SUID and SGID bits. A program carrying them runs as the owner of the file whoever starts it; when such a program has a hole, the thing to do until the patch is installed is to remove those bits (`examples/fixes/pkexec_setuid.wye`). It is small too, and the state before is still a single number; but undoing it means **putting privileged bits back**. The undo itself loosens, so it gets two more safeguards than the first (see "the rules the executing program keeps" below).

There is no writing files, deleting files, changing owners or restarting services: write any of those names and the type layer rejects it.

**Rules** (written once in the front end and once in Chitin, like the earlier sections):

- **Only a fix can act.** `fs::tighten`, `fs::demote`, `Outcome::…` and receipts written in a `check`, a `probe` or their functions are rejected by the type layer; a fix cannot use `Finding::…` either. A fix takes no parameters and its return type can only be `Outcome`.
- **Which file is acted on is written in the contract, neither wider nor narrower**: `tightens` and `demotes` are a table each. Acting on something undeclared is rejected, and so is declaring something and not acting on it, and so is declaring one action and taking the other; a fix declares at least one action. Paths follow the rules of 4.2: a string literal, written in full, a single file (not a directory). One file may be under both `stats` and `tightens`: looking and changing are declared separately, and being allowed to look is not being allowed to change. One file cannot be declared for both actions. A contract has at most 8 paths, those looked at and those changed counted together.
- **Each action is taken at most once per execution**: the action on one file can be written in only one place in the program, not inside a loop, not inside a function. So "how many changes can this fix make at most" needs no computing: it is the number of paths in those two tables.
- **An action hands back `Result<Option<Change>, FsError>`**: `Ok(Some(receipt))` means the change was just made, `Ok(None)` that the bits were not there and nothing was touched, `Err` that the change could not be made (no such file, not a regular file, the system refused).
- **Four conclusions**: `Outcome::done(receipt, "…")` changed, `Outcome::reverted(receipt, "…")` could not finish and put back, `Outcome::nothing("…")` nothing to change, `Outcome::failed("…")` could not change. The first two cannot be written without a receipt; the last two take none. Messages follow the rules for `Finding` (a string literal, one line of ordinary text), and a fix has at most 8 conclusions. Only the `fix` itself can conclude; a function cannot hand back an `Outcome`.
- **A fix can still look**: everything in the standard library that a check can use, it can use, and not one rule of permissions, termination or budget is relaxed. Acting once costs the same as looking once: 64 extra steps; receipts cost nothing extra.
- **Policy has two separate lines**: `tightens` says under which directories, or which files, a mode may be tightened, `demotes` says where SUID and SGID bits may be removed, each for itself. The scopes for reading and stat-ing do not count; an action whose line is missing may not be taken anywhere.

**Receipts: every change is accounted for exactly once** (S18). Only an action that really changed something hands back a receipt (`Change`). A receipt is one change that has been made, and it has only three places to go:

- into `Outcome::done(receipt, "message")`: this change stays;
- into `Outcome::reverted(receipt, "message")`: this change is put back;
- `a.with(b)`: two receipts joined into one, which then goes into one of the two above.

The rule is one sentence: **along every path through the program, every receipt arrives at exactly one of these places.** The same goes for the conclusion: once computed it has to be handed over, and a fix hands over one. Taken apart (in the type layer; Chitin checks it again the same way):

- **No dropping.** `_` does not match a receipt, nor a value that may hold one (`Ok(_)` and `let _ = fs::tighten(…)` are both rejected); the side of a `let … else` that does not match must not be carrying a receipt (`let Ok(None) = … else` is rejected; `let Ok(c) = … else` and `let Ok(Some(c)) = … else` are fine, because what does not match is only `Err` and `Ok(None)`). Reaching the end of the program or a `return` with something still unaccounted for is rejected; so is reaching the end of a round, a `break` or a `continue` with a receipt obtained inside the loop.
- **No using twice.** Handed over is gone: `change.with(change)`, or giving it to one conclusion and then to another, is rejected.
- **Paths must agree.** After the arms of an `if` or a `match` (those that left with `return` do not count), what is still held must be the same: one arm cannot account for a receipt while another does not. An arm that should end the fix does so with a `return` carrying its conclusion.
- **A loop cannot account for a receipt from outside it**: the loop may run no round at all, or several. Accounting for it and leaving with `return` is fine: having left, there is no next round.
- **Kept only where it can be watched**: immutable variables in the body of the `fix`. Not in functions (neither parameters nor return values), not in tuples or arrays, not in mutable variables; a fix has at most 64 variables holding receipts and conclusions.

The way it is checked is deliberately dull, so that Chitin can do it over again without inference: each such variable has one bit; walking the program, a read clears the bit; where paths part, what is left is compared; where the program leaves, nothing may be left.

It buys three sentences, and the "how changes are accounted for" section of the card prints them:

- On a path that says "changed" or "could not finish, put back", a receipt is held: without one those two conclusions cannot be written. **When it says changed, something really was changed.**
- On a path that says "nothing to change" or "could not change", no receipt was ever obtained: one obtained has to be accounted for, and those two conclusions take none. **No change stays behind quietly.**
- Every receipt obtained in this execution is in the one conclusion handed over. **Either all of it stays or all of it is put back; never half.**

A fix with two actions therefore cannot leave out "what happens to the first when the second cannot be made". `examples/fixes/account_files_world_writable.wye`:

```rust
    let Ok(passwd) = fs::tighten("/etc/passwd") else {
        return Outcome::failed("cannot change the mode of /etc/passwd");
    };
    match fs::tighten("/etc/group") {
        Ok(Some(group)) => match passwd {
            Some(passwd) => Outcome::done(passwd.with(group), "/etc/passwd and /etc/group are no longer writable by others"),
            None => Outcome::done(group, "/etc/group is no longer writable by others"),
        },
        Ok(None) => match passwd {
            Some(passwd) => Outcome::done(passwd, "/etc/passwd is no longer writable by others"),
            None => Outcome::nothing("/etc/passwd and /etc/group are already not writable by others"),
        },
        Err(_) => match passwd {
            Some(passwd) => Outcome::reverted(passwd, "cannot change the mode of /etc/group; the change to /etc/passwd was put back"),
            None => Outcome::failed("cannot change the mode of /etc/group"),
        },
    }
```

Fold the two cases of the `Err(_)` arm into a single `Outcome::failed(…)` and the checker says (in Chinese; translated):

```
error: `passwd` (Option<Change>, which may hold a receipt) is not accounted for alike on these paths: handed over on some, still held on others
```

**The card** gains three sections: what is changed, how changes are accounted for, and how it is undone (translated here; the tool prints Chinese):

```
fix crontab_world_writable

What it changes (checked: these are all the actions the program can take, each at most once)
  remove "writable by others": /etc/crontab

What it can look at (checked: exactly what the program uses, no more, no less)
  attributes: /etc/crontab

What it cannot do
  look at or change any other file; change content, delete anything, loosen a mode, use the network, run a command

How changes are accounted for (checked: every receipt an action hands back is accounted for exactly once on every path)
  When it says "changed" or "could not finish, put back" it holds a receipt, and every receipt obtained this time is in it; when it says "nothing to change" or "could not change" it never obtained one

How it is undone (rules kept by the program that executes it, not checked here)
  A receipt is handed over only for a change really made, and the state before is recorded before acting. On "changed", the changes of this execution all stay and a credential for undoing each is handed over; on any other conclusion, or if execution stops half way, whatever was done is put back as it was

Conclusions it can reach (checked: only these 5; what it reads does not appear in a conclusion)
  changed: /etc/crontab is no longer writable by others
  nothing to change: there is no /etc/crontab
  nothing to change: /etc/crontab is already not writable by others
  could not change: cannot see the mode of /etc/crontab
  could not change: cannot change the mode of /etc/crontab

Limits (checked: not exceeded even in the worst case)
  steps: worst case 166, budget 200
  memory: reads no files
  always terminates: every loop is bounded; no division by zero, no arithmetic overflow
```

**The rules the executing program keeps** (`chitin-run`). These are what the "how it is undone" section of the card refers to. They are obligations of the interpreter, not results of the checker, and the card says so. What the checker establishes is "where receipts go"; that "a receipt really stands for a change" rests on these:

- **A fix goes through a different entry.** The system handed to the entry that executes checks has, by its type, no hands: the six ways of looking are in `System`, the two ways of acting are in a separate `Hands`. Give a fix to the entry for checks and it runs not one step; the entry for fixes does not execute checks either.
- **A receipt is handed over only for a change really made, and the state before is recorded before acting**: which action, the path, the mode bits before and after, and the device and inode numbers of the file; for removed privileged bits, also the file's status-change time (ctime) right after the change.
- **Changes stay only if the conclusion is "changed".** On any of the other three conclusions, or if execution stops half way (steps used up, the listener table unavailable), the changes already made in this execution are put back in reverse order. What cannot be put back is said out loud, not passed over: the command line exits with 5.
- **The receipts in the conclusion must match the changes made.** When execution ends, the receipts inside the conclusion handed over must be exactly the changes made in this execution; if not, that is a "should not happen" case: stop, and put everything back. A program Chitin admitted cannot get here; this is the second line.
- **Every change that stays has a credential**, one line of text: `tighten|666|664|device|inode|/etc/crontab`, or `demote|4755|755|device|inode|seconds.nanoseconds|/usr/bin/pkexec`. With it the change can be put back (`chitin undo`). Before putting it back the interpreter looks: is the file at that place still the one that was fixed, and are its mode bits still what the fix left; if not, it leaves the file alone and says why. A credential covers only these two actions and can only put back the bits that were removed.
- **Putting privileged bits back takes two more checks.** The file's ctime must still be the one on the credential: if its content, owner or mode bits were touched afterwards the ctime has changed, and the bits are not put back (a program whose content was replaced should not get SUID again on the strength of an old credential). And after putting them back the interpreter looks once more; only if they are really there does it count as put back.
- **As when looking, no symbolic link is followed and only regular files count**; the change is made through the very handle that was checked, so swapping the path half way cannot redirect it.
- **Checked once more on the way out**: is the path in the contract's table for this kind of action, and has this action already been taken in this execution. Chitin has checked both; this is the second line.

**What was not done, and what is not guaranteed:**

- **Only receipts and conclusions are used exactly once.** Resources such as file handles and locks are not in the language yet; which types are used exactly once is fixed by the language, and a program cannot define its own.
- **It is still rigid.** An action can be written in one place only and not in a loop, so "tighten every file in this directory" cannot be written; to change several files, write several calls. Receipts cannot enter functions, so the arms that account for them have to be in the body of the fix; and while a receipt is still wrapped, every early exit has to unwrap it and account for it again.
- **A credential for removed privileged bits is a licence to put them back.** `chitin undo` checks that what the credential says matches the file as it is now; it does not check that it issued the credential. Someone who can obtain a credential and run `chitin undo` could most likely change the mode directly anyway; but a system that uses this should guard credentials like permissions, and preferably keep its own record of those it issued and honour only those (`TRUSTED_BASE.en.md`).
- **ctime has a granularity.** A file touched right after the change, within the same clock tick, cannot be told apart.
- **A fix should not be executed automatically.** The language cannot control who presses the button: a system that uses it should have a person read the card before execution, and keep the credentials for that person afterwards.
- **It does not guarantee that the change is right**, or that the system still works afterwards, just as a check is not guaranteed to find the right thing. Remove the SUID bit of a program and whatever legitimately relied on it is gone as well; whether to remove it is up to whoever wrote and approved the fix.
- **Undoing is not going back in time.** Only those bits are put back; whatever else was done to the file after the fix is not its business, and a file that has been replaced or touched is left alone.

**Acceptance** (a second table in `crates/wye-perms/tests/attacks.rs`; 32 attacks in S15, 64 since S18, each to be rejected by the named layer for the named reason):

| Attack | Stopped by |
|---|---|
| Acting in a check, a probe or their functions; a check giving a fix's conclusion; writing the type of a receipt in a check | Types (only a fix may use it) |
| Declaring `tightens` or `demotes` in the contract of a check | Syntax |
| Writing a file, loosening a mode, changing the owner, deleting a file, running a command, using the network in a fix | Types (not in the standard library) |
| Declaring `writes` or `exec` in the contract of a fix | Syntax |
| Acting on an undeclared file; changing a file declared only under `stats`; declaring one action and taking the other | Permissions |
| Going around with `..`, a whole directory, a wildcard, look-alike foreign letters; the path in a variable, or read out of a file | Permissions (the spelling of paths; string literals only) |
| The same action in two places; in a loop; one file declared for both actions | Permissions |
| Hiding the action in a function; handing a receipt to a function; having a function conclude for it | Types (no receipts in functions; only the `fix` concludes) |
| Changed, but saying nothing to change, or could not change | Types (a receipt not accounted for) |
| Not changed, but saying changed, or put back | Types (a receipt is required) |
| Dropping a receipt: `Ok(_)`, `Some(_)`, ignoring the result, naming it and leaving it, hiding it in a `let … else` | Types (a receipt cannot be dropped) |
| Accounting for one receipt twice; leaving early half way; accounting for it on one path only; computing a conclusion and not handing it over | Types (exactly once) |
| Putting a receipt into a tuple or a mutable variable; accounting in a loop for a receipt from outside it | Types (kept only where it can be watched) |
| Using what was read as the conclusion; a newline inside a conclusion; giving a check's conclusion | Same layer and same rule as for checks |
| A contract that says more than is done, kept for later; not saying what is changed | Permissions |
| Changing a file the policy does not allow; a file the policy only allows looking at; removing the SUID bit of a file the policy only allows tightening | Policy |

### 4.9 Axioms (S16, implemented)

A probe is compiled into another program (4.7). That program often already has code for the job at hand (recognising an IP address, computing a checksum) which is not worth writing again in Wye, and some of which cannot be written in Wye. For the probe to use it means calling code outside the program, and the checker cannot see outside code.

This language does not open a door for "embed a piece of another language". One thing can be done: **write down what that code looks like, say plainly that it is taken on trust, and print it.** That is an axiom:

```
axiom fn host_bits(net: Str max 4K) -> Int
    ensures result >= -1 && result <= 128
    budget steps 200;

probe allow_line(line: Str max 4K) -> Option<Int>
    budget steps 600
    total
{
    let Some(rest) = line.trim().strip_prefix("allow ") else {
        return None;
    };
    let Some((net, _)) = rest.split_once(";") else {
        return None;
    };
    let net = net.trim();
    if net == "all" {
        return Some(128);
    }
    // The outside code hands back -1 when it cannot make sense of the address.
    let bits = host_bits(net);
    if bits < 0 {
        return None;
    }
    Some(bits)
}
```

(`examples/probes/allow_line.wye` makes sense of one `allow address;` line of an nginx configuration and hands back how wide the admitted network is. Taking the address apart is not written here; it is left to code that already exists outside.)

An axiom is a function with a head and no body: what it takes, what it hands back, what it requires of its arguments (`requires`), what it guarantees about its result (`ensures`), and how many steps one call is counted as (`budget steps N`). It is called the same way as any function, also from the probe's own functions.

- **Only a probe can use one.** In the file of a check or a fix it is rejected, and it cannot be written in a module. The package format has nowhere to put an axiom and `wye build` makes no package from a program that has one; Chitin rejects a check or a fix that contains an axiom. So **a program sent to a node cannot call any code outside the program**, exactly as before axioms existed.
- **The steps are mandatory**: `budget steps N`, from 1 to 1,000,000, written last and closed with a semicolon. Steps are the only budget an axiom has.
- **Data in, data out.** Parameters and the value handed back are `Int`, `Bool`, `Str`, and `Option`, `Result` and tuples built from them; not an array, and not a type the probe defined (S23): the code outside does not know it, so pass the parts.
- **If the value handed back contains text, how long it can be must be written** (S17), after the return type: `-> Str max 64`, `-> Option<(Str, Str)> max 255`. It speaks of every piece of text inside, from 1 byte to 1M. Of any other text in a probe the checking side can say where it was cut from; of this one it cannot, and knows only that it is no longer than this number, so the steps for scanning and cutting it afterwards are computed from this number (4.4). A value with no text in it may not have a `max`; nor may a function (how long the text it hands back can be is computed from its body).
- **What it requires of its arguments is checked.** A parameter that holds text must have a `max` (how much the outside code accepts), and `requires` is written as in a function's contract (4.1). At every call the text given must be no longer than `max` and the numbers given must meet `requires`; if that cannot be shown the call is rejected, as with a function that has a contract (4.4), only the diagnostic says "axiom".
- **What it guarantees, and its steps, are taken on trust.** The caller uses `ensures` as known: after `let bits = host_bits(net);` above, `bits` is between -1 and 128; a relation written in `ensures` (`result <= a`) is used the same way. The steps are entered into the probe's worst case as the number written (4.4). Without an `ensures` the number handed back can be anything and has to be bounded by the probe before it is used in arithmetic. How long the text handed back can be is taken on trust too, and used the same way: as known.
- **Written means used**; a probe has at most 8. The name may contain only lowercase letters, digits and underscores and be at most 64 bytes, since it is used as it stands for the name of the outside function; it cannot be the name of a function. An axiom takes no type parameters.

**What is checked, what is taken on trust, and what can be watched at run time:**

| | |
|---|---|
| Checked | The part the probe wrote itself, through all four layers as before; at every call of an axiom, that the arguments meet its requirements |
| Taken on trust | What it guarantees (`ensures`, and how long the text it hands back can be); how many steps a call costs; that it stops; that it touches nothing besides computing a value |
| Looked at again at run time | Whether the value it hands back is of the type agreed, within the guaranteed range, in keeping with the guaranteed relations, and holds no text longer than agreed. If not, this call has no result |
| Cannot be watched | How many steps it really takes, whether it stops, what it touched. For these the only way is to read that code |

The second look is not superfluous: when the probe was checked, "no index out of range", "no arithmetic overflow" and "this loop runs at most so many rounds" may all have used an axiom's guarantee. If the guarantee is false, none of that counts. So the generated Rust compares the result with `ensures` right after every call, measures every piece of text handed back, and ends with `Refused::Broken` if either does not hold, rather than carry on from a false premise; the interpreter does the same and stops on the spot with no result.

**Printed.** The card gains a section, and the one-line summary says so too. The tool prints them in Chinese; in translation:

```
probe allow_line  probe, input at most 4 KB, gives Option<Int>; touches nothing itself, trusts 1 axiom (host_bits); worst case 574 steps (budget 600); reads no file; always terminates (axioms counted as written)

  Taken on trust (not verified: these functions are code outside the program; what they guarantee and what a call costs is what the program says, and nobody has checked it)
    host_bits(net: Str max 4K) -> Int, guarantees result >= -1 && result <= 128, each call counted as 200 steps

  What it cannot touch
    The probe itself touches nothing: no files, ports or processes; it cannot write, use the network or run commands. What the outside functions above do is beyond this check
```

Like everything else on the card, these words are generated by fixed code from the core representation and are not copied from the source.

**`wye trust file-or-directory…` prints the trusted base of a program**: what has been checked; what is taken on trust, in three parts (the checker and whoever executes it, what this program brought along itself, what comes from others); and last, what nobody guarantees. Axioms are listed under "what this program brought along", every one of them:

```
  Taken on trust: what this program brought along
    1 axiom: code outside the program; its body is not here and nobody has checked it. Each line below is what the program says, and is believed as written:
      host_bits(net: Str max 4K) -> Int, guarantees result >= -1 && result <= 128, each call counted as 200 steps
    Watched at run time: whether the value it hands back is of the kind agreed and within the guaranteed range. If not, this call has no result
    Not watched: how many steps it really takes, whether it stops, what it touched. For these the only way is to read that code
```

For a program without axioms this part is one sentence, "None. It uses no axioms: apart from the standard library it calls no code outside the program", and that is what it says for the 20 example checks and the other probes. With `--json` it is `trust`. This listing is about one program; what the system as a whole has to trust is in `TRUSTED_BASE.en.md`.

**When written as Rust** (4.7) an axiom gets no body. The generated code calls `super::axioms::host_bits(…)`, and a comment at the top of the file lists every function that has to be supplied:

```rust
//! 这个文件里的探针用了公理：程序外面的代码，没有核对过。下面这几个函数要放在 `super::axioms` 里：
//!
//!     pub fn host_bits(net: &str) -> i64
```

("The probes in this file use axioms: code outside the program, not checked. The following functions have to be in `super::axioms`.") `wye rust --axioms crate::some_module` looks somewhere else; the argument can only be the path of a module and anything else is rejected (it is written into the generated code as it stands). If the types do not match, the Rust compiler rejects it. Several probes in one file may use the same axiom, but it has to look the same in each.

**An axiom that hands back text hands back borrowed text in Rust** (S17). For `axiom fn host(url: Str max 4K) -> Option<Str> max 255 budget steps 300;` the function listed is:

```rust
//!     pub fn host<'a>(url: &'a str) -> Option<&'a str>
```

The text handed back has the same lifetime as the text received. So what the outside code hands back can only be a piece cut from the text it was given, or text written into the code itself (an axiom that receives no text at all can hand back only `&'static str`). It cannot make a new piece of text and hand that back, and it is the Rust compiler that watches this. "Text can only be cut shorter, never joined longer" therefore still holds in a probe, and the generated code still needs no extra memory for text. Something that has to make new text, "to lower case" or "decode", an axiom cannot do. On the interpreter's side an axiom hands over a copy of the text; whether it was cut from the input cannot be watched there, and only the length is measured.

**Compared with the interpreter.** When the interpreter executes a probe, its axioms are supplied by whoever calls it (`chitin_run::Axioms`); an axiom that is not supplied, gives no result, gives the wrong type or breaks its guarantee stops execution on the spot with no result, and its steps are charged first, as written. Eight axioms were put into the random probes, two of which deliberately break their own guarantees (one hands back a number outside its range, one hands back text longer than it said), and the generated Rust and the interpreter were each run: 821 probes (537 with axioms), 41,120 calls, every result the same; a broken guarantee was noticed 1,347 times, each time by both.

**When a probe is written straight to machine code** (S21, 4.10) an axiom is an address for the linker to fill in: the `.o` carries an undefined symbol `wye_axiom_host_bits`, and whoever uses the `.o` supplies it. What comes back is looked at again here too, and more strictly than on the other two paths: a text that is handed back has its origin checked on the spot (it must be a piece cut from a text given in this very call), because no Rust compiler stands behind the machine code to see to it.

What an axiom does not guarantee: **that what it says is true.** Once a probe uses an axiom, "within permissions, stops, within budget" speaks only of the part the probe wrote itself.

### 4.10 Straight to machine code (S20, S21, first version implemented)

Rule two in section 1 says the back end can be replaced: interpret first, then generate Rust, then our own back end. This is the first version of the third: **`wye native` writes a probe straight to x86-64 machine code** (`crates/wye-native`). The core representation goes in and what comes out is the bytes the processor executes, without going through the Rust compiler, an assembler or a linker; every byte is written by this crate. Like the other crates it has no third-party dependency, and it contains no `unsafe`.

```
wye native probe.wye... -o probes.o      a file for a linker (ELF), one function wye_<name> per probe
wye native probe.wye --exe -o program    a Linux program that runs by itself: give it the texts on the command line and it prints the result
                                          (a probe with one text in and one buffer of bytes out: reads standard input, writes standard output)
```

- **Only probes admitted by Chitin are accepted.** Checks and fixes are not turned into machine code, for the same reason no Rust is generated for them (section 5): a program sent to a node is interpreted by the node. Not one line of the package format, Chitin or the interpreter changed for this version.
- **Each probe is one function**, following the System V calling convention (the one C uses on Linux):

  ```c
  uint64_t wye_passwd_line(const struct { const uint8_t *ptr; uint64_t len; } *texts, uint64_t *out);
  ```

  `texts` is the probe's texts and `out` points to where the result goes. It returns 0 when there is a result; 1 when a text is longer than its `max`; 2 when there is no result. These are the same as `TooLong` and `Broken` in the generated Rust. How the result is laid out is fixed, in "words" of 8 bytes: an integer or a boolean is one word; a text is two, its address and its length in bytes; `Option` and `Result` put one word of tag in front; a tuple is its members one after another; of the types a probe defines (S23), a `struct` is its members one after another, and an `enum` with more than one case puts one word in front saying which case it is and leaves room after it for the widest case. With `--layout` the command line prints what is in every word.
- **A probe that writes into buffers supplied from outside takes one more parameter** (S26):

  ```c
  uint64_t wye_tokens(const struct text *texts, uint64_t *out, uint64_t *const *outs);
  ```

  `outs` points to the addresses of the buffers, one after another. The first word of a buffer is how many members it holds, and the members follow; members that are bytes stand one after another, filled up to a whole number of words. The probe clears that first word on entry and neither looks at nor clears what is after it. The command line prints how much room each one needs. Each must be aligned to 8 bytes and overlap none of the others: that is up to the program that uses the probe, and the machine code cannot see it.
- **For a probe without axioms the machine code is complete in itself.** It calls nothing outside, makes no system call, has no address for a linker to fill in, and runs wherever it is placed in memory. The pieces that handle text (comparing, finding, trimming white space at both ends, reading an integer, cutting piece by piece) are written straight to machine code as well and follow every probe. It touches these places in memory only: the texts it is given (read-only), the place for the result, the buffers supplied from outside if there are any, and its own stack. A text it hands back can only point into one of the texts it was given, or at text written in the program, which follows the code.
- **The most stack it can use is a number known when it is compiled.** Every variable and every value half-way through a computation has a fixed place in one block of memory (the frame), which is opened on the stack once on entering the probe and cleared to zero. Even the variables of a function need no fresh copy for each call. A frame may be 64 MB at most; a larger one is not compiled (before buffers the limit was 1 MB, too small for a large one). The "most stack used" the command line prints is the frame plus the saved register and a few return addresses; what the function behind an axiom uses itself is not included.
- **A function that calls itself still uses that one frame** (S25). Before the call, what this level still needs afterwards (the function's variables, the values half-way through a computation) is pushed onto the machine stack, and it is put back in place on return. How many levels can be pushed at once is stated (4.1) and how much each pushes is known at compile time, so the most stack used is still a computed number, and the "most stack used" figure includes it. For `calc` it says 19,056 bytes, of which the frame is only 536 and nearly all the rest is what 64 levels push; measured in the tests, the deepest use was 18,216. The counter takes one slot of the frame, and on entry the depth is compared first and the counter looked at second, as in the generated Rust.
- **A buffer sits whole in the frame** (S24), like an array: one word for how many there are now, then room for it full. `[Str; max 4096]` is 8 + 4096 × 16 bytes. Before adding, the count is compared with the most written in the type; before taking and changing, the index is compared with the count now: what is written can only be this buffer's own slots. The frame is pushed word by word and cleared to zero in full on every call: if the stack is too small, that is found page by page while pushing, never by stepping over; the price is that every call clears as much as the frame is large, so a buffer's `max` should not be far above what is needed. **The program that uses the probe has to provide a stack that large**; the "most stack used" figure is there for it. A program made with `--exe` runs on the stack the system gives it when it needs no more than 4 MB; when it needs more, the program brings a stack of its own (S27, below). A buffer lent to a function, or supplied from outside (S26), is not moved: only its address is in the frame. `tokens` writes out up to 1 MB and uses 712 bytes of stack itself. When a function that calls itself lends a buffer of its own level, what is lent is the copy pushed onto the stack, and what is put back in the frame on return is the buffer as added to. Where the members are bytes, the number is compared once more with 0 to 255 before it is written.
- **The translation is statement by statement, with no optimisation**: an expression is computed and put in its slot of the frame, and read back when it is needed. What this version is after is agreement, not speed.
- **Steps are not counted**, as in the generated Rust: every loop is finite by structure, and Chitin has computed the worst case. Arithmetic is still checked; an index is compared again before the member is taken (once against the count recorded in the array, once more against the greatest count written in its type; an index into a text against the number of bytes that text has; for a buffer see the previous point); before `substr` cuts, both ends are checked to fall on character boundaries; a `match` where no arm fits stops as well. Every write into the frame is compared at compile time against which slot it is and how large that slot is: if the types in the core representation do not fit, compilation is refused, and nothing is written elsewhere.
- **Probes that use axioms are accepted too** (S21). The body of an axiom is outside the program, so the machine code leaves an address for the linker to fill in: the `.o` gains an undefined symbol `wye_axiom_<name>` and a relocation table (`.rela.text`), and whoever uses the `.o` supplies the function:

  ```c
  void wye_axiom_host_bits(const uint64_t *args, uint64_t *out);
  ```

  `args` points to the arguments one after another, laid out like a result (a text is two words, an integer one); `out` points to where the result goes, cleared to zero before the call. Both pointers point into the probe's own frame; the stack is aligned to 16 bytes before the call. `--layout` prints what is in every word on both sides. For a probe without axioms the file is byte for byte what it was before this was added. `--exe` does not accept probes that use axioms: a program that runs by itself has no place for the function from outside.
- **Every word that comes back from outside is looked at before it is used.** Chitin relied on the axiom's guarantee when it checked the probe (4.9), so if the guarantee fails the probe must not go on. After the call: the tag of a boolean, an `Option` or a `Result` may only be 0 or 1; a number must be in the range `ensures` gives, and a relation written in `ensures` must hold (computed in 128 bits, so a large product cannot hide a failure); no text may be longer than its written `max`. If any of these fails the probe returns 2 and goes no further.
- **A text that comes back has its origin checked**, and this is stricter than the other two paths. In generated Rust the Rust compiler watches where a text comes from (4.9); behind the machine code there is no compiler and what comes from outside is only an address, so it is checked on the spot: a text that is not empty must lie entirely inside one of the texts given to the axiom in this call, with both ends on UTF-8 character boundaries; otherwise the probe returns 2. For an empty text the address is not looked at and is replaced by one of the probe's own. So **an axiom that hands back text and has no parameter that carries text is not accepted by this back end** (refused at compile time, with the advice to use `wye rust`): all it could hand back is text fixed in the outside code, and the origin of that address cannot be checked. Likewise an axiom that hands back a fixed text is fine for the interpreter and for generated Rust and stops here; the three paths differ on this point on purpose.
- **The function outside is still taken on trust**: whether it stops, what it costs, what it touches, whether it writes anywhere other than `out`: the machine code has no say in any of these.
- x86-64 only; the file for a linker is ELF only.

The program `--exe` produces is for trying things and for tests: static, depending on no library, a few KB; it uses two system calls, `write` and `exit`. The piece that takes the arguments from the command line and prints the result is written straight to machine code too.

**From a probe with one text in and one buffer of bytes out, the program reads standard input and writes standard output** (S26). The returned value is printed on standard error. When it is an `Err` or a `None`, not one byte goes to standard output and the program ends with 3, so whatever uses it next gets either the whole or nothing. What is read is first checked to be UTF-8; if it is not, the probe never sees it and the program ends with 65. Too long is 1, no result is 2, anything on the command line is 64, failing to read or write is 74. It uses one more system call, `read`.

**A probe that writes out in any other shape can become a program too** (S27): two texts, two buffers, members that are not bytes. The texts still come from the command line; after the result, each buffer is printed on a line of its own, `name = [member, member]`, with bytes printed as numbers. The buffers sit in a block of memory of the program's own, 512 MB at most all together; beyond that no program is made (the file for a linker still is). For this shape the buffers are printed even when the result is an `Err` or a `None`: whether something half-written is in them is for the reader to judge.

**A probe that needs more than 4 MB of stack becomes a program that brings its own stack** (S27). The file gains one more segment of readable and writable memory, which takes no room in the file; once the program has checked how many arguments it got, it moves the stack pointer to the top of that block and carries on. When the usage is wrong, the message is still given on the stack the system provided. How large the block is: the "most stack used" plus what this piece itself keeps on the stack, rounded up to whole pages. Below 4 MB, the file that comes out is byte for byte what it was before.

```
$ wye native path_dirs.wye --exe -o path_dirs
$ ./path_dirs '/usr/local/bin:/usr/bin::/bin'
3
out = ["/usr/local/bin", "/usr/bin", "/bin"]
```

`path_dirs` splits a line of directories separated by colons, drops the empty ones, and writes one member per directory into `out`.

```
$ wye native examples/probes/passwd_line.wye --exe -o passwd_line
$ ./passwd_line 'root:x:0:0:root:/root:/bin/bash'
Some(("root", 0, "/bin/bash"))

$ wye native examples/probes/tokens.wye --exe -o tokens
$ echo 'let x = 42;' | ./tokens
Ok(5)
word 0 let
word 4 x
mark 6 =
number 8 42
mark 10 ;
```

**Whether it agrees is settled by comparing with the interpreter.** Nobody has checked this back end, and the comparison is all it has to show. The machine code is really loaded into memory and really executed by the processor: the same probe and the same text, once through the interpreter and once through the machine code, and the results must be the same. 66 probes written by hand or taken from the examples (every construct is used; five of them take two texts and are fed pairs of awkward texts) and 45,004 made at random (24,864 of them using axioms; counting the hand-written ones, 33,796 using buffers, 5,450 with a function that calls itself, 7,173 with a function that takes a buffer and 19,531 writing into buffers supplied from outside, where every member written is compared as well), 2,498,557 calls in all, without one difference (these are the numbers of the rerun after adding lending and writing out; a randomly written byte access mostly cannot show that its index is inside the text and does not pass the check, so fewer probes are admitted than the ninety-odd thousand before text could be looked at byte by byte). Every call is also checked for three more things: that a text handed back points where it may; that nothing was written on either side of the place for the result; and how deep the stack went, which never exceeded the computed limit, and for some probes reached it exactly. Programs that "would overflow" or "would index out of range", compiled without going through Chitin, stop when they get there; the index into a text and the start and length of a `substr` were tried the same way (S22), and so were adding to a full buffer and reading or changing a member that has not been put in yet (S24), and a depth that goes below its limit, does not get smaller, or is outside its range from the start (S25). The example that works out an expression was also fed four million random expressions: both sides said the same every time, and the deepest the stack went was 18,216 bytes against a stated limit of 19,056.

On the axiom side, the functions outside are really called by the machine code in the tests: 1,538,356 times, and each time it is also checked that the stack was aligned on entry and that `out` had been cleared. Two of the axioms in the random probes deliberately break their guarantees, and a few more were written specially to hand back bad things (a text pointing outside the arguments, a text cut in the middle of a character, a tag that is neither 0 nor 1, a stale address hidden behind a `None`, a relation whose product exceeds 64 bits): in the 31,335 calls where a guarantee was broken, the interpreter and the machine code both stopped every time; the things only the machine code can detect (origin, tags) have tests of their own, one by one.

Breaking the back end on purpose: six places at S20, five caught; the sixth is the second comparison of an index (the one against the count in the type), and removing it changes no result: it guards against the count recorded in the array being wrong, which a correct program never reaches. The checks added for axioms were removed or falsified one at a time, and all twenty-two were caught by the tests (five slipped through on the first pass, and were caught only after tests were added for exactly those). The checks added for looking at text byte by byte (S22) were broken one at a time as well: fourteen places, thirteen caught (three slipped through on the first pass and were caught, again, only after tests were added); the one left is the line in `substr` that looks whether "start plus length" overflows, and removing it changes no result, because the comparison right after it stops the same thing. Like the second comparison of an array index, it is kept on purpose.

The checks added for buffers (S24: whether it is full before adding; the index against the present count before changing and before reading; the count going up by one; the count being cleared at the declaration; the limit on the frame; the stack limit of the stand-alone program) were broken in fourteen places, and twelve were caught. With the "is it full" check removed the test process simply crashed: it really did write outside the buffer. The two left are the two comparisons before changing a member (against the present count, and against the limit written in the type): removing either one changes no result, since each covers for the other. The checks added for functions that call themselves (S25: looking first at how many runs are left, taking one off each time, handing back the stated value when they are used up, the three comparisons of the depth, which parts are pushed and put back and in what order, how the most stack used is worked out, the limit on the stack) were broken in twenty-two places, and all were caught; two slipped through on the first pass (a depth that does not get smaller, and compiling however large the stack) and were caught only after tests were added for them. The checks added for lending buffers, putting in bytes and writing into buffers supplied from outside (S26: emptying them on entry; whether the number put in lies between 0 and 255; one byte to a member; which copy is lent; working out the index and the value before finding the address; and, in the piece that reads standard input and writes standard output, every rule about what is UTF-8, too long, reading and writing in parts, writing nothing on an `Err`) were broken in thirty-three places, and all were caught; three slipped through on the first pass (finding the address before working out the index, or the value, when changing a member; and taking a partial write for a complete one) and were caught, again, only after tests were added.

At S27 the table was redone as a whole, no longer by picking places: in the four files that translate, handle text, make the program and write the file, every conditional jump was removed once and reversed once (the condition swapped for its opposite), and the places that record a comparison and that pick a jump by operator were reversed as well; in the pieces that handle text, every "is this byte", "is not", "lies within" and "fewer than so many left" was removed once, and the first two reversed once. 348 places in all. Another 103 were written by hand in the manner of the earlier rounds: what the earlier rounds broke, rewritten against the present code, plus the entry and exit of a probe, the axioms, and the new pieces that make a program. 451 places; each was first run on Windows against the tests that load the machine code into memory, and those not caught, and those that only run on Linux, were then run on Linux against every test. On the first pass 41 were not caught. After tests were added and the run repeated, 23 were caught; the 18 left change no result whether removed or altered, and each was looked at to see why. Four are second checks kept on purpose (before changing a buffer member and before taking an array member, the comparison against the limit written in the type, two ways of breaking each); the comparison against the limit when a buffer is printed is of the same kind. The line in `substr` that looks for overflow of "start plus length". In the check of where a text came from, "the start is within the length of this text", changed to "within, or exactly at the end": the line right after it (whether the text fits between the start and the end) still stops it. When trimming, the second half first looks whether anything is left; that line is never reached, because when the first half uses everything up it ends straight away and never hands over to the second. `nth` without first checking for a negative index: a negative index is taken as a huge number, the pieces are walked to the end, and the result is still none. `collect` compares how many are asked for with how many fit; at both places that call it the two numbers are always equal, so the comparison changes nothing. When checking UTF-8, going on past the end reads the zero byte that follows, which neither starts a character nor continues one, and the result is the same; when the last character lacks its tail, the extra byte read is again that zero, which is not taken for a tail, and the result is still "not UTF-8". When writing out, a failure ends the program, and `write` returning zero for a piece that is not empty cannot happen here. Putting arguments in one by one as they are computed: a function that does not call itself and takes no buffer is not called again by anyone between its arguments being put in place and the call, so the order does not matter. One more was a mistake in the table itself: "the frame cleared one word short" was first written as pushing the counter and then clearing one fewer, which left the frame the same size; rewritten to clear one fewer and nothing else, the test process dies on the spot. The tests added: the texts given placed between pages that cannot be touched; whether the frame was cleared; an axiom handing back text inside an `Option`, where a `Some` has its origin checked and a `None` ignores what follows; a guarantee met exactly at both ends of its range; characters that differ by one byte from a kind of white space; an assignment whose right-hand side reads the variable being assigned; a call whose argument is itself a call; splitting on `\r` and then walking the lines; a program that prints its buffers after the result and brings its own stack; a program that reads standard input and gets no result. Two more places cannot be reached by a program Chitin admits and are tried only by compiling without it: changing a buffer member, where the index is computed before the value; and an `Option` handed back by an axiom whose tag is neither 0 nor 1.

On real Linux: the programs it produced were run 10,108 times and printed exactly what the interpreter said; probes made at random were also turned into programs one by one and run, 1,548 programs and 8,931 runs, with all five additions among them and 444 whose buffers are printed after the result; programs that bring their own stack were run the same way, and one with a 48 MB frame runs too; `tokens`, which writes bytes out, was fed the source of every example and the first part of each on standard input and wrote the bytes the interpreter said, and on more than three thousand four hundred pieces of bytes it agreed with the Rust standard library on what is UTF-8; the `.o` it produced was joined by the GNU linker to a piece of hand-written assembly, and the call went through. For the two examples that use axioms the functions outside are supplied by that assembly, and without them the linker refuses. The encoding of every kind of instruction (116 forms) was read back by GNU objdump.

**The back end has caught up with the five earlier additions** (S27). Looking at text byte by byte, types of one's own, buffers, functions that call themselves, lending buffers and writing out: each of S22 to S26 had already brought the back end along. What this round added is the two things the stand-alone program still lacked (the two paragraphs above), and a stricter comparison: on every call, each text given is placed on its own between two pages of memory that cannot be touched, once against the page before it and once against the page after, so that reading one byte too many kills the test process on the spot; and after every call the frame is checked for any word that was not cleared. All five additions appear among the random probes, and so do probes that use three or more of them at once.

**Whether to optimise a little was measured, and this round does not.** On Windows, the same probe and the same text were run through the interpreter, the machine code and the generated Rust (`-O`), in nanoseconds per call: `auth_line`, which reads one line of the sshd log, 3,121 / 150 / 155 for a successful login, 2,715 / 118 / 116 for a wrong password, 3,778 / 165 / 111 for PAM, 1,602 / 64 / 6 for an unrelated line; `passwd_line` 1,720 / 70 / 131; `fstab_line` 4,218 / 233 / 198; `quoted_line` 890 / 46 / 25; `calc`, which works out an expression, 21,955 / 227 / 47 for a short one and 90,287 / 895 / 191 for a nested one; `tokens`, which cuts text into words, about 880,000 / 8,700 / 4,700 for 696 bytes and 93.8 / 0.918 / 0.506 milliseconds for 65,424 bytes. Machine code against the generated Rust: between 0.5 and 1.9 times on the probes that read a line, about 1.8 times on the one that walks byte by byte, about 4.8 times on the one that calls itself; the interpreter is 20 to 100 times slower than the machine code. On the unrelated line the machine code is ten times slower than Rust, which is the fixed cost of clearing the whole frame on every call: a probe with a 48 MB frame, made into a program, takes 15 to 20 milliseconds per run on Linux. The reasons not to optimise: the gap is small and not out of line; every optimisation is code that nothing checks, and the table of deliberate breakages would have to be redone; S35 will rewrite this back end in Wye, byte for byte, and the simpler the back end, the easier that is.

**What joining it to a Rust program looks like** is shown by a complete small example in `examples/native/`: two probes that use axioms (`allow` and `proxy_pass` in an nginx configuration) become one `.o`; the Rust side declares the two probes, supplies the bodies of the two axioms, and everything is linked into one program. The one place that calls a probe is `unsafe` and wrapped in a function; the two axiom functions are `unsafe` entry points too, and turn into safe Rust at once. No C cross-compiler is needed: Rust's own linker (`rust-lld`) is used, with the `.o` handed to it as a link argument.

**A probe in real use was run side by side.** The probe of 4.7 that reads one line of the sshd log was produced both ways (the generated Rust is the one in use now; the machine code was produced for this) and fed the same logs: 50,877 lines of sshd log from fourteen days on our own servers, and with the lines derived from them (cut in half, lengthened past `max`) 64,878 lines in all. The two results were compared down to the address and length of every text, and not one line differed. The machine code took 80 nanoseconds a line and the Rust 35: it does no optimisation, and being more than twice as slow was expected. **The one in use has not been replaced**: it is still the generated Rust. Switching would gain nothing and would give up the Rust compiler standing behind it.

What it does not guarantee: like the other back ends, **not that the probe reads the text correctly**; and also, **it has not been checked itself**. What Chitin checks is the core representation; the step from there to machine code is taken on trust, and no Rust compiler looks at the result afterwards (`TRUSTED_BASE.en.md`).

## 5. Chitin and the interpreter (first version implemented)

One trade-off decides the whole design: **the side that finds proofs may be untrusted; the side that checks them must be small.**

| | Front end `wye` | Chitin `chitin` and the interpreter `chitin-run` |
|---|---|---|
| Where it runs | Where programs are written | On every node |
| What it does | Parses, type-checks, computes permissions and bounds, finds reasons, produces the package | Starting from the bytes of the package, checks types, permissions, termination and budget again, and executes only what it admits |
| Trusted? | No. It may be slow, wrong, or rewritten wholesale | It is the trusted base. It must be small enough to read line by line |
| Dependencies | Anything | None of the front end's code, no third-party dependencies; statically linked with musl, about 720 KB |

- **An unchecked program cannot be handed to the interpreter; the types forbid it.** The interpreter accepts only `chitin::Admitted`, a value that can only be obtained from Chitin and whose program can be looked at but not changed.
- **Two independent pieces of code.** Chitin and the front end share only `wye-core`: the definitions of types and of the core representation, the standard-library table, the price table, the rules for paths and messages, and the package reader. The checks of types, permissions and bounds are written separately on each side and compared by differential testing. If a *rule* is wrong (both sides faithfully implementing the same wrong rule), differential testing will not find it. That takes reading section 4.
- **Chitin checks the contracts of functions itself, too.** The package carries the contract and nothing else; walking the body against the contract, keeping that account and looking it up at every call is done from scratch by Chitin's own code, which accepts no number computed by the front end. A malformed contract (requirements that do not match the parameters, a text parameter without `max`) is rejected at the type layer; an `ensures` that does not hold, or arguments that do not meet the contract, at the budget layer.
- **The front end finds reasons; Chitin only checks them** (4.3). This is the first place where "the side that finds proofs may be untrusted; the side that checks them must be small" really divides the work: in the earlier layers there was nothing to find, and Chitin simply recomputed the same way; which relations between variables to use is the result of a search and cannot be recomputed. What Chitin gained is two things: it keeps the relations from the program itself (written separately from the front end's code), and it does the multiplications and additions a reason prescribes. None of the search code is in Chitin. A reason that is wrong, superfluous, missing or attached to the wrong place can only lead to rejection.
- **Chitin does not care whether a program is well written.** An unused variable or an `else` that can never be reached is rejected by the front end and ignored by Chitin: they do not affect "within permissions, stops, within budget".
- A bug in the front end should not cause a permission violation: at worst it produces a package Chitin does not admit.
- And a bug in Chitin? Permissions have a second line (the interpreter compares the path with the contract on the way out), steps and bytes have a second line (the interpreter counts and stops), arithmetic has a second line (checked operations). Types have no second line, but values are distinguishable by type at run time and execution stops on a mismatch.
- **A program that acts goes through a different entry** (S15, 4.8). The system handed to the entry that executes checks can only look; by its type it lacks the two things that act. A fix is executed only when given to its own entry, which records the state before, is responsible for putting it back, and at the end compares the receipts in the conclusion with the changes made (S18). So on the path "a node executes a check", adding fixes added nothing that can be done.
- **Chitin does not know about generics; an axiom it counts as the number written** (S16, 4.1, 4.9). By the time a generic function reaches Chitin it is ordinary functions: among the types Chitin knows there is no type parameter, and reading one is a rejection. Axioms appear only in probes: Chitin checks their shape (has a contract, has no body, states how long the text it hands back can be if it hands back any, steps within range, no two of a name, no more than 8) and that the arguments at every call meet the requirements, and counts the steps as the number written; an axiom in a check or a fix is rejected.
- **Types of your own are checked by Chitin itself** (S23, 4.1). What it knows is the table of types in the package and the numbers: every type mentions only types placed before it, every type is used, none is over the size limit; the values given when one is made match in number and type; whether a `match` is exhaustive is read off the table of types (`cover.rs`, written separately from the front end's); the ranges of members it records for itself. It does not know the names and has no use for them.
- **Buffers are checked by Chitin itself too, though only in probes** (S24, 4.1, 4.3). That a buffer has one declaration and four uses is checked in the type layer; how the length follows `push`, what is taken after a branch and what lapses on entering a loop Chitin records with its own code, and the reasons and invariants brought along are, as before, only checked. A buffer in a check or a fix is rejected: there is none in a program sent to a node. The same holds for lending one (S26): who may be lent, whether the types agree at both ends and whether a buffer is lent twice in one call belong to the type layer; verifying a function that takes a buffer on its own, and which relations still count after lending, belong to the budget layer.
- **Functions that call themselves are checked by Chitin itself too, and only in probes** (S25, 4.1, 4.4). The type layer looks at how they are written: which parameter is the depth, whether its range is within 0 to 64, whether that position at every call to itself is "the depth minus a number of at least 1", whether what follows `else` is a constant. The budget layer looks at whether the result falls below the lower end, and computes steps and memory from scratch. One in a check or a fix is rejected.
- **In the interpreter**, such a function compares its depth on entry (within the stated range, smaller than the level above) and then looks at the counter; the function's variables are saved before the call and put back after it. The interpreter's own stack is computed as well: Chitin first works out how many levels deep execution can nest (the levels of one body times the greatest depth; over 2,048 is rejected), and the interpreter opens a stack to match.
- Nodes **interpret** the core representation Chitin admitted; no Rust is generated for checks, and no machine code either (both are only for probes, 4.7 and 4.10). Reasons: a node has no Rust compiler and should not have one; compiling a binary elsewhere and sending it would make the node trust that place, which is exactly the trust Chitin exists to remove; counting steps and bytes in an interpreter is a few lines, so the budget is also enforced at run time; and adding a Rust back end later changes none of the earlier layers. The price is that the interpreter is part of the trusted base.

The command line on a node:

```
chitin check <package>...                 check, do not execute
chitin run --facts <file> <package>       check, then execute on this machine (Linux)
chitin run --sandbox <file> <package>     check, then execute in a staged environment
chitin fix <package>                      check, then execute a fix on this machine: it really changes things (Linux)
chitin fix --sandbox <file> <package>     check, then execute a fix in a staged environment
chitin undo <credential>...               put back the changes a fix left
```

Exit codes: 0 nothing found (fix: changed, or nothing to change; undo: everything put back), 1 hit, 3 cannot check (fix: could not change, put back, or stopped half way), 4 not admitted by Chitin, 5 a change could not be put back, 2 usage error. `run` does not execute a fix, and `fix` does not execute a check.

- What has to be trusted is listed item by item in `TRUSTED_BASE.en.md`: how many lines each, and the known holes.

## 6. What stage one does not guarantee

- **That the result is right.** A program can keep its contract and reach a wrong conclusion. Functional correctness arrives gradually from stage two on.
- **That the contract should have been approved.** A contract is never wider than what the program uses, but "should this check read `/etc/shadow`" is not something the language knows. That is for policy and people. So before deployment a person still reads the card and the trust root signs.
- **What many checks can carry out together.** One check has at most 8 findings, so at most 3 bits. If many checks read the same file and each carries a little, the total is more. What stops that is the forge's limit on the number of tools and a person reading cards (the card says which file it reads and which sentences it can say), not the language.
- **How long it ran.** Running time is information too, and stage one ignores it. The budget governs "how much at most", not "how much, unobservably".
- **Exact time.** Steps are bounded; time is not sealed. A step took at most 90 ns on the machine we measured (4.4); slower machines and slower disks take longer.
- **A compromised build machine.** A malicious build environment is not defended against.
- **Whether an axiom tells the truth** (S16). Once a probe uses an axiom, "within permissions, stops, within budget" speaks only of the part the probe wrote itself: what the outside code touched, whether it stops and how many steps it takes has been checked by nobody. Only one thing can be watched at run time, namely whether the value it hands back keeps its guarantee (a number within its range, text no longer than it said). That is why every axiom is printed on the card and in the trusted-base listing (4.9); checks and fixes, which are what is sent to nodes, cannot use axioms.
- **Whether a fix changes the right thing, or should change it at all** (S15). What is checked is "only the changes written in the contract, each at most once", and "every change made is accounted for in the conclusion" (S18); whether the system is better for it is up to whoever wrote and approved the fix. That "a receipt exists only for a change really made", and the rules for undoing, are kept by the executing program, not established by the checker (4.8).

## 7. First use

Spine's forge, connected on 2026-12-23: a model writes a check from one sentence and rewrites it from the diagnostic when rejected; a person recompiles it on their own machine, reads the card and signs; every node checks again from the bytes of the package and executes only what is admitted. The signature answers "did we approve this"; Chitin answers "does this program keep its contract". Both must pass.

Five things learned from real use:

- **Keeping the contract is not being right.** The first tool actually deployed gave a false alarm. It looked at whether `sshd_config` allows root to log in with a password, and kept its contract perfectly, but that configuration began with an `Include` line, the included file took effect first, and the program could not see it. `examples/07` has the same problem. The real fix was for the language to be able to list a directory, which was added later (`fs::read_dir`); `examples/13` looks at the main file and the included directory together and agrees with `sshd -T` on our own servers, including the ones that would have given the false alarm.
- **Whether it is right still takes a person reading the program.** With directory listing available, the first version the model wrote still had a mistake: when the same setting appeared twice it took the later one, and sshd honours the first. It passed all four layers and its conclusion was correct on the servers as they were; it was found by reading the program.
- **A diagnostic has to say which way to change.** When a program went over its steps, the model's first reaction was to raise the budget, and it went round several times without passing. After the diagnostic gained "the budget cannot be raised further; lower the number of bytes read in", it was fixed in one go.
- **With a checker as the backstop, the model need not think for long.** Asking the model to reason at length before writing sometimes spent the whole output on reasoning and delivered no program; writing directly and fixing on rejection takes a few seconds per tool, and the share of correct ones did not drop.
- **Giving the model a library that has been read saves rewrites, not mistakes.** Code such as "cut a line into a name and a value" or "take the n-th column" was written afresh by the model for every tool, and it has been written wrong (splitting on spaces only, so that a tab shifts every column). Those functions are now written once, tested, and carried with the integration code as a module, which the model imports with `use`; the person who signs sees the text of the imported functions under the program; the nodes do not know a library exists, since what they receive is still the package after linking. On the same questions the share of correct tools did not go up (169 of 170 before, 168 now), while the average number of rewrites went down; and there is one more way to be wrong: applying a library function to a file that is not "one setting per line". Functions in the library are never changed once shipped, only added: the same source must compile to the same package on any day, or what gets deployed later is not what the signer read.

## 8. Relation to Rattle

What is borrowed is ideas from Anthropic's research preview [Rattle](https://github.com/anthropics/rattle): code, contract and proof are separate and people read only the contract; a function without a contract cannot do IO; types are linear by default (only half of that landed in stage one, see 4.1); the checker is small and independent and the proof-finding side is untrusted; the trusted base is listed item by item.

**None of its code is used** (its licence would allow it): it describes itself as a research preview not recommended for production, supports only x86-64 Linux, and takes hours to build, while what we need is a small pure-Rust checker that fits on every node. Wye takes up the half Rattle lists under open problems: permissions in types, budgets in contracts, distribution to many nodes, and contracts that someone who does not know type theory can read.

## 9. Open source

**Open, Apache-2.0.**

- The whole point of Chitin is "do not trust, check for yourself". A checker whose source cannot be seen asks people to trust us, which is the same as not having it.
- The language depends on other people, and on models, writing it. Whether a model can write Wye depends on how much grammar, how many examples and how many diagnostics are public.
- Apache-2.0 includes a patent grant and is the licence Rattle uses, so borrowing ideas raises no licence awkwardness.
- Security does not rest on secrecy: the guarantees come from Chitin's check and the trust root's signature, not from others being unable to see the code.

**Open**: the language (grammar, front end, core representation, standard-library table), Chitin, the interpreter, examples and tests.
**Not open**: Spine's integration code, the forge's policy (allowed directories, evaluation set), any keys or production configuration.

The repository is <https://github.com/wyelang/wye>. It does not include the commit history from before publication.

## Current state

As of 2026-12-28, stage one is done: the four layers of checking (syntax, types, permissions, budget), the package, Chitin, the interpreter. Stage two has begun: probes, and the back end that writes them as Rust; the first probe (reading one line of an sshd log) is compiled into a program in real use. After that, programs can define their own functions; then came modules (one file using functions from another) contracts on functions (a function with a contract is checked once by itself, and its callers look only at the contract), and relations between variables (where the separate ranges of the numbers are not enough, the front end finds a reason and attaches it to the program, and Chitin checks it; a function's contract can also relate its parameters to each other and its result to its parameters), and arrays with indexing (a group of values with a bounded count; whether an index can go out of range is settled by checking), and fixes (programs that act, with the actions they can take written in the contract as well; there is one action today, and what was done can be undone), and generic functions (written once, with one instance made for each type used, on the writing side only) and axioms (a probe calling code outside the program has to state what that code guarantees, and every axiom is listed on the card and in the trusted-base listing), and then one bound on type parameters (`Eq`: values of that type can be compared for equality) and axioms that hand back text (with its greatest length written after the return type), and then receipts (an action hands one over only when it really changed something, and it is accounted for exactly once on every path, checked by the front end and by Chitin separately) with a second action, removing the SUID and SGID bits, and then loop invariants (relations that hold throughout a loop between numbers changed in it: the front end finds them and attaches them to the program, and Chitin checks that each holds on entering the loop, after a round, and after an assignment). Stage three has begun (S20): the first version of our own back end, which writes a probe straight to x86-64 machine code without going through Rust (4.10); then S21: probes that use axioms can be produced too, and every word the function outside hands back is looked at before it is used. Then S22 (looking at text byte by byte: `text[i]` is the i-th byte, `text.len()` the number of bytes, `text.substr(…)` cuts a piece, and a byte is written `b'x'`; whether an index is in range is verified the way it is for arrays, and all four paths, the interpreter, the generated Rust, the machine code and Chitin on the node, have followed). Then S23 (types of your own: a `struct` is a few named members side by side, an `enum` is one of several cases, each of which may carry values; data only, no methods, and a type cannot contain itself; a `match` on an `enum` of your own must be exhaustive too; functions, generic functions, modules and probes can all use them, and all four paths have followed). Then S24 (buffers: an array held in a mutable variable that can be appended to one member at a time, up to 65,536 members; that it is not full where something is added, and that an index taken or changed is among the members already put in, are both verified; probes only, with the interpreter, the generated Rust and the machine code following, and the package and the nodes untouched). Then S25 (functions that call themselves: the header states how deep at most and how many times the body runs at most, and what constant is handed back once those are used up; the depth goes down at every call to itself, and the worst-case steps and the most stack used are both computed; probes only as well, with all three paths following). Then S26 (handing out bytes: a buffer can be lent to a function, which adds to it; a probe can write into buffers supplied from outside; there is a new kind of member, `Byte`, and a buffer may have up to 1,048,576 members; the machine-code back end can also make a program that reads standard input and writes standard output; probes only again, with all three paths following). Then S27 (the back end catches up: it can produce every one of the five earlier additions; a program that runs by itself now takes a probe that writes out in any shape, and one that needs more stack brings its own; the table of deliberate breakages was redone as a whole; speed was measured, and this round does not optimise). **Programs run**: write a `.wye`, `wye build` makes a package, and `chitin run` on a node checks again from the bytes and executes only what it admits.

**It is connected to its first real system** (section 7); the integration code is not in this repository. This is a first version: tested, and not audited by anyone outside the project. Programs with functions have been sent to nodes too: the nodes of that system were first all upgraded to understand version 1 packages (4.6), and only then was the model that writes the programs told that functions exist. Modules are a matter for the side where programs are written, and nothing changed on the nodes; that system now has exactly one module available, a small library of functions that have been read and tested (section 7); any other module name is rejected. Programs whose functions carry contracts have been sent to nodes as well: nodes have to understand version 2 packages, and the order was the same as when functions were added: every node was upgraded first, and only then were contracts allowed. The model that writes the programs has not been taught contracts: what it writes are small functions used once or twice in one check, where the computed bound is the same number with or without a contract; when the request spells a contract out, it can write one. Programs that carry reasons have been sent to nodes as well: nodes have to understand version 3 packages, and the order was the same again. The model that writes the programs has not been taught relations either; when a request spelled out the one comparison, the checker found the reason for the program it wrote without being told. Programs that use arrays have been sent to nodes as well: nodes have to understand version 4 packages, and the order was the same once more. The model has not been taught arrays either, and the lines in its prompt saying there are no arrays and no indexing were left alone, since for the model that is still the safe way to write; when a request spelled the syntax out, it wrote a program with arrays, including the length test an index needs in front of it. Fixes are connected too (4.8), by a different road: that system already had one fix that is only done when a person clicks, "remove other-writable from one file", and it is now a Wye fix written from a fixed template. Only the path is filled in; the writing side runs the four layers, and the confirmation box shows the checked card. Only after the person confirms is it sent to that one node, where Chitin checks it again before anything is touched; it hands back a credential, and the change can be undone with it. Fixes do not travel in signed directives, and the model that writes programs has not been taught fixes: a fix that turns up on the road for checks is refused by the writing side and by the node. A path that cannot be written in Wye (one with spaces or non-ASCII characters) still uses the old built-in action. On real machines it has only been tried on files we created ourselves: changed, nothing to change, and undone, once each. Generic functions are connected too: they exist only on the writing side, so the two places in that system that write programs and show cards to people understand them once they carry the new checker; what a node receives is still an ordinary package, and no node had to be upgraded for them. The model that writes the programs has not been taught generics either; when the request spells that function out it can write one, and one such tool has been sent out, with the right conclusion on every machine. The same goes for a bounded type parameter (`T: Eq`): again only those two places changed, and one tool written on the spot has been sent out, with the right conclusion on every machine. Axioms are not connected and cannot be: they are for probes only, and a tool sent to a node cannot call any code outside the program. The second action and receipts are connected too (4.8): that system could report "a SUID file that appeared after the baseline" but had no way to fix it, and it now has a fix that is only done when a person clicks, "remove the SUID bit", again a Wye fix written from a fixed template and travelling the same road; the older "remove other-writable" fix was rewritten to trade a receipt for "done". Nodes have to understand version 6 packages, and the order was the same: every node was upgraded first. This fix has no built-in fallback: if the path cannot be written in Wye, it cannot be fixed this way and a person has to deal with it. Undoing it puts privilege bits back, and a credential is only a line of text, so the nodes of that system keep their own record of the credentials they have handed out: one that is not on record, or has been used once, is refused; and if the record cannot be written, the change just made is put back on the spot. On real machines it has only been tried on files we created ourselves: changed, undone, a credential with every number right that this node never handed out (refused), and the same credential used a second time (refused), once each. Programs that need a loop invariant have been shipped too: nodes have to understand version 7 packages, and the order was the same again, every node upgraded first and only then the gate opened. The model that writes programs has not been taught this either; when a request spelled out the way to write it (remember which line the first occurrence was on, and later look that line up again), the checker found the invariant for the program it wrote by itself, one such tool was shipped, and the findings on every server agreed with looking at the file directly. Programs that look at text byte by byte have been shipped too (S22): nodes have to understand version 9 packages, and the order was the same again, every node upgraded first and only then the gate opened. The model that writes programs has not been taught this either; when a request spelled out `name[i]`, `name.len()` and `b'_'` it wrote such a program, one tool was shipped, and the findings on every server agreed with looking at the file directly. The first attempt that time was not usable: the model left out the line that leaves when a name is too long, and read 1K of the file instead of the 8K it was asked for (walking byte by byte is not amortised, and without that line the steps for 8K do not fit). All four layers passed, but the real file is larger than 1K and the tool could only say it cannot check. That was seen by reading the program; the checker has no say in such things, and that one was not deployed. Programs that define types of their own have been shipped too (S23): still a version 9 package, with one more feature bit and a type table after it, and the order was the same again, every node upgraded first and only then the gate opened. The model that writes programs has not been taught this either; when a request spelled out the `struct` and `enum` definitions and how a value is made, it wrote such a program in one go, one tool was shipped, and the findings on every server agreed with looking at the file directly. One thing worth knowing was seen when the program was read: for the case "a line that cannot be understood" it wrote a skip rather than "cannot check". The request had not said what to do in that case, and the files on those servers have no such line. The back end that goes straight to machine code (S20) is not connected: it is for probes only and nothing changed on the nodes; the probes compiled into programs in that system still go through the generated Rust. Buffers (S24) and functions that call themselves (S25) are not connected either: they exist only in probes, and neither the nodes of that system, nor the model that writes programs, nor the tools it ships were changed for them.

```
wye/
  Cargo.toml                 workspace
  LICENSE  NOTICE            Apache-2.0
  TRUSTED_BASE.md            what has to be trusted, item by item, and known holes (English: TRUSTED_BASE.en.md)
  crates/wye-syntax/         lexer, parser, syntax tree, diagnostics, reading in the modules a file imports
  crates/wye-core/           types, standard-library table, core representation, rules, price table, package, size with calls expanded, axioms written out for people
  crates/wye-types/          type checking (front end); whether a match is exhaustive (exhaust.rs); the front end's own pass over receipts (once.rs)
  crates/wye-perms/          permission checking, card, policy (front end)
  crates/wye-bounds/         termination and budget (front end); finding reasons is here too (linear.rs); the trusted base of one program (trust.rs)
  crates/wye/                command line wye: parse, check, build, rust, native, trust
  crates/wye-rust/           writes probes as Rust
    src/emit.rs (statement-by-statement translation)  runtime.rs (the small piece every generated file carries)
    tests/same.rs            the generated Rust is really compiled and compared with the interpreter
  crates/wye-native/         writes probes straight to x86-64 machine code
    src/asm.rs (the encoding of each instruction)  lower.rs (translation, statement by statement)  rt.rs (the pieces that handle text)
    src/elf.rs (the file for a linker, the runnable program)  show.rs (the piece of the runnable program that reads arguments and prints the result)
    tests/same.rs            the machine code is really loaded and executed, and compared with the interpreter; on Linux the programs are also run and a linker joins the object file
    tests/jit/mod.rs         loads machine code into memory and calls it on a separate stack, and connects the functions behind axioms (the only unsafe in this crate)
  crates/chitin/             Chitin: starting from the bytes of the package, checks the four things again
    src/lib.rs  types.rs  cover.rs (match exhaustiveness)  perms.rs  once.rs (receipts accounted for exactly once)  bounds.rs  proof.rs (checks the reasons and invariants a program carries)  stack.rs
    tests/agree.rs           what the front end admits or rejects, Chitin concludes the same
    tests/tamper.rs          change any one thing in an admitted program and it must be rejected
  crates/chitin-run/         the interpreter, and the node command line chitin
    src/eval.rs (does what the program says and keeps the account)  value.rs  system.rs (the six ways of looking at the system, and the two ways of acting)  linux.rs (the real system)
    tests/random.rs          differential test on random programs: front end, Chitin and real execution reconcile
    tests/run.rs             standard-library details, the interpreter's obligations, the 21 examples in various environments, how it stops when an axiom hands back a wrong value
    tests/fix.rs             fixes: changes stay only on "changed", everything else is put back; what cannot be put back is reported; it stops when the receipts in the conclusion do not match the changes made
    tests/stack.rs           the deepest programs checked and executed on a quarter-size stack
    tests/speed.rs           how long a step is (not run by default)
  examples/*.wye             21 examples
  examples/probes/*.wye      sample probes: making sense of one line of an sshd log, of one line of fstab (with a function), of one line of passwd (with an array), of one nginx allow line (with an axiom), of one nginx proxy_pass line (with an axiom that hands back text), of one `name="value"` line (byte by byte), of the first token of a line (cut byte by byte), the same again handing back types of its own (a token, or why none could be cut), a word written twice in a row in a text (the words collected in a buffer), an indented outline laid out as a tree (nodes in a buffer that record the indices of other nodes), arithmetic with parentheses (a function that calls itself), and a piece of source cut into tokens and handed out as bytes (written into a buffer supplied from outside, the buffer lent to functions)
  examples/modules/*.wye     module examples: four modules (one of them holding types), and four checks that use them
  examples/fixes/*.wye       sample fixes: three
  examples/native/           joining the machine code to a Rust program: two probes that use axioms, with the axioms' bodies supplied in Rust
  examples/sample.policy     a sample policy
```

**None of the ten crates has a third-party dependency.**

- **21 examples** pass all four layers, are admitted by Chitin, and reach the expected finding in environments with and without the problem. `01`–`06` are the six kinds of check from the old format; `07`–`21` are things the old format could not do (ignoring commented lines, counting accounts with UID 0, accounts with empty passwords, a set of database ports, comparing a number taken from a configuration file, deciding from two files together, deciding from a main file and the directory it includes, taking the n-th white-space-separated field of a line and looking at mount options, taking two numbers and comparing their difference, subtracting two numbers of which only the order is known, cutting a line into seven fields and looking at three of them together, using one "take it if there is one, otherwise keep the old value" on text and on numbers alike, going back to compare with the first time when a setting is written twice, looking for bytes that should not be in a user name, taking a line apart into a record with named members and then telling several cases apart). `14` uses three functions of its own; the two functions of `15` have contracts; `16` has a subtraction that can only be shown not to overflow from the relation between its two numbers, and carries one reason; `17` collects a line into an array and takes members by index; `18` uses one generic function at two types, and its package is byte for byte that of two functions written by hand; `19` changes an index as it goes and uses it to go back for a member of an array, and carries one loop invariant; `20` looks at user names one byte at a time, and the index that takes a byte rests on one reason; `21` defines two types of its own: a line of `/etc/group` is a `struct`, and "blank, unreadable, a group" is an `enum`, and leaving out one of the three cases fails the check. Every function of the standard library is used by at least one example.
- **The budget of every example is written from the computed worst case:**

| Example | Worst-case steps | Budget | Reads in |
|---|---|---|---|
| `01` file exists | 69 | 100 | no file |
| `02` `03` file contains a text | 8,280 / 8,285 | 10,000 | 256 KB |
| `04` mode bits | 86 | 100 | no file |
| `05` one port | 15,427 | 20,000 | no file |
| `06` one process | 53,699 | 60,000 | no file |
| `07` sshd password login | 5,615,718 | 6,000,000 | 256 KB |
| `08` accounts with UID 0 | 6,045,807 | 7,000,000 | 256 KB |
| `09` accounts with empty passwords | 8,142,959 | 9,000,000 | 256 KB |
| `10` a set of database ports | 20,547 | 25,000 | no file |
| `11` password expiry | 11,600,004 | 12,000,000 | 256 KB |
| `12` two files together | 16,113,895 | 17,000,000 | 512 KB |
| `13` main file and included directory | 9,056,602 | 10,000,000 | 128 KB |
| `14` mount options of /tmp (with functions) | 6,690,890 | 7,000,000 | 16 KB |
| `15` warning before password expiry (functions with contracts) | 8,274,707 | 9,000,000 | 32 KB |
| `16` local port range (with a reason) | 2,792,670 | 3,000,000 | 64 KB |
| `17` login shells of system accounts (with an array) | 7,180,478 | 8,000,000 | 64 KB, arrays 224 bytes |
| `18` password hash and days between changes (generic function) | 4,245,746 | 4,300,000 | 32 KB |
| `19` PermitRootLogin written twice (loop invariant) | 2,644,127 | 2,800,000 | 64 KB, arrays 8 KB |
| `20` bytes that should not be in a user name (byte by byte) | 682,075 | 700,000 | 64 KB, arrays 8 KB |
| `21` members of privileged groups (types of its own) | 7,418,049 | 7,500,000 | 64 KB |

  The ones that process a file line by line are in the millions because the worst file is 256K of newlines. On a real server `07` took 1,951 steps and 0.15 ms; `13` took around 5,000 steps and about half a millisecond on each of several servers. `14` needs over six million steps for only 16K: every line is cut by spaces and then by tabs, twice, to find two fields, which comes to about four hundred steps per byte. It has not been run on a real server yet. `15` also cuts every line twice, and 32K comes to over eight million steps. `16` cuts every line only once, and 64K comes to 2.8 million steps. `17` cuts every line once, collects it once and scans two of its fields a few times each, and 64K comes to over seven million steps. `18` compares every line with two names, and 32K comes to over four million steps. `19` first collects the lines into an array and then looks at them one by one, and 64K comes to over 2.6 million steps. `20` also collects the lines into an array first (at most 256 of them) and limits each user name to 32 bytes before looking at it byte by byte: with both the number of lines and how much of each is looked at bounded, 64K takes only 680 thousand steps; without the limits it would be "lines × the longest line" (4.4). `21` cuts every line at a colon three times and reads one number, and 64K comes to 7.4 million steps; putting a line into a type of its own and taking it apart again adds only a dozen or so steps per line.
- **12 sample probes** (`examples/probes/`). `allow_line` uses one axiom (4.9): worst case 574 steps, 200 of which are the number the axiom states for itself; it is listed on the card and in what `wye trust` prints. The axiom of `proxy_pass_line` hands back a piece of text (the host in a URL, at most 255 bytes): worst case 624 steps, 300 of which are the number the axiom states for itself, and the three comparisons made with that text afterwards are each counted at 255 bytes. `quoted_line` reads a line such as `name="value"` and looks for the closing quote one byte at a time (skipping whatever follows a backslash), which cutting at separators cannot do: worst case 225,530 steps, carrying two reasons. `next_token` cuts one token off the front of a line and hands back (which kind, the token, the rest), the kinds being name, number, quoted text and symbol; handing the rest back to it gives the next token, and that is how a line is cut up, the innermost step of a lexer: worst case 393,412 steps, carrying four reasons; the tests use it to cut whole lines and compare every token with what it should be. `token_or_error` does the same thing and hands back the probe's own types instead: a token is a `struct` (which kind, and the piece of the original text), the kind is an `enum`, and the three ways cutting can fail are another `enum` that carries numbers, so neither the reader nor the code that uses it has to remember "which kind is 1, 2, 3 and 4": worst case 393,430 steps, also carrying four reasons. `doubled_word` (S24) collects the words of a text in a buffer of at most 4,096 members and then looks for a word written twice in a row: worst case 2,948,819 steps, the buffer booked at 65,536 bytes, carrying three reasons, one for the place that adds and two for the places that take. `outline` lays an indented outline out as a tree, the whole of it in one buffer: every node is a `struct` of the probe's own that records which node is one level up and how many lines hang directly under it; finding the level above, adding one to its number of children (by replacing that node with a new one) and finally walking back to the root, every place that adds and every index is verified: worst case 14,662,633 steps, the buffer booked at 12,288 bytes, carrying thirteen reasons. `calc` (S25) computes an expression with parentheses, multiplication and division before addition and subtraction, parentheses at most 64 levels deep: the function that reads one expression calls itself at a parenthesis and at an operator; worst case 11,958,808 steps, carrying ten reasons. The five ways it can fail (not an expression, nested too deep, runs used up, a number too large, division by 0) are an `enum`. `tokens` (S26) reads a piece of source of at most 64 KB and writes the tokens in it, in a fixed format, byte by byte into a buffer supplied from outside: which kind, from which byte, and the original text, one token to a line; the four functions that write a byte, a text and a number all add to a buffer they borrow: worst case 132,916,274 steps, memory booked at 1,048,595 bytes, carrying six reasons. The tests feed it the source of every example in this repository and compare byte by byte with a tokenizer written separately; what was really spent was at most a little over thirty-eight million steps. The ten that use no axioms say "None" in that part of their listing.
- **8 module examples** (`examples/modules/`): the module `text` (three functions that cut text) and the module `mount`, which uses it; the check `tmp_mount_options` imports both, is the same check as `14`, and produces a package identical to it byte for byte; the check `weak_password_hash` (does `/etc/login.defs` still have new passwords stored with MD5 or DES) uses another function of `text`: worst case 7,747,291 steps, budget 8,000,000, reads 32 KB, and it reaches the expected finding in 6 staged environments. The two functions of the module `login_defs` have contracts: `wye check` on the module alone prints how many steps one call of each costs at most (1,606,693 and 1,607,243); the check `password_warn_age` imports it, is the same check as `15`, and its package is identical byte for byte as well. The module `group` holds two types and a function (S23); the check `privileged_group_members` writes `use group::{Line, parse};`, is the same check as `21`, and its package is identical byte for byte too.
- **3 sample fixes** (`examples/fixes/`): `crontab_world_writable` (the one printed in 4.8; worst case 166 steps, budget 200), `account_files_world_writable` (two actions, on `/etc/passwd` and `/etc/group`; worst case 157 steps, budget 300; when the second cannot be changed, the receipt held for the first goes to `Outcome::reverted` and the change is put back, and without that arm the fix does not pass the check) and `pkexec_setuid` (the second action, removing the SUID and SGID bits of `/usr/bin/pkexec`; worst case 166 steps, budget 200). All three are within the sample policy, each reaches the conclusions it should in staged environments, and the changes that stay can be put back with their credentials.
- **952 negative cases** (syntax 210, types 469, permissions 88, budget 173, policy 12), each specifying the token the diagnostic must point at and what it must say. 40 of the 469 type cases are about modules; where the fault is inside an imported module, the case also specifies which file the diagnostic must point at. The 261 permission and budget cases are also handed directly to Chitin, bypassing the front end, and are rejected at the same layer. 52 of the cases are about generics (14 of those about the bound), 45 about axioms, 40 about receipts and the second action, 10 about numbers that change inside a loop, 28 about looking at text byte by byte, 120 about types of your own, 51 about buffers, 60 about functions that call themselves, and 92 about lending buffers and writing bytes out.
- **Change any one thing and Chitin rejects it**: replacing the type of every expression in the 20 examples with another, removing or widening each permission or changing its path, lowering the step and byte budgets by one, removing `total`, raising the `max:` of a read. All rejected. Structural tampering (a call with one argument fewer, a `match` with one arm fewer, a changed variable number, `return` replaced by `break`), any single bit flipped in a package and truncation at any position can only lead to admitting a program that keeps the rules or to rejection, never to a crash. The same goes for functions: pointing a call at another function, swapping two functions, changing the number of variables or parameters by one, removing or adding an entry of the function table, putting a system call or a finding inside a function. All rejected. And for contracts on functions: a malformed one (requirements not matching the parameters in number, a text parameter with no maximum length, a range that is empty or limits nothing) is rejected; one that does not hold (`ensures` narrower than what is computed, `requires` narrower than what a call gives, `max` shorter than the text given) is rejected; one that was widened and still holds, or removing the contracts altogether, gives a different program that keeps the rules, and it is admitted with the bound unchanged to the step. And for reasons: remove one, move it to another expression or make it show something else, and the program can no longer be computed and is rejected; a malformed one (a multiplier of 0, pointing at a relation not yet known, out of order, one more than is needed) is rejected; one with a larger multiplier that still shows the bound, or a whole reason doubled, is another correct reason, and the program is admitted with the bound unchanged to the step. A malformed relation in a contract, and one that does not hold at a call or inside the function, are rejected as well. And for arrays: an index raised by one or made negative; the reason that shows an index removed, moved, or made to show something else; the memory budget of the arrays lowered by one byte; the variable holding an array made mutable; one more member put into an array, or a member of another type; an array inside an array; an array passed to a function as an argument; an index put on a variable that is not an array. All rejected. And for fixes: a fix's package rewritten as a check's version, a check's as a fix's, or as the version without receipts (version 5); an action in the contract removed, added, given another path, or moved from one table to the other; the same action taken once more; an undeclared file acted on; an action moved into a loop; the path replaced by a variable; a check's conclusion given in a fix; the budget lowered by one. All rejected, and so is putting an action into every sample check, probe and function. And for receipts: acting and dropping the result altogether; changing and then saying "nothing to change" or "could not change"; not changing and saying "changed" or "put back"; accounting for the same receipt twice; writing `_` where a receipt is received; joining one receipt fewer where two are joined; making the variable that holds a receipt mutable, giving it another type, or putting it in a tuple. All rejected. Replacing "changed" with "put back" still accounts for the receipt: it is a different program that keeps the rules and is admitted, but the card no longer says the same thing and the fingerprint changes. And for axioms: a malformed one (contract removed, a body put in, text handed back without its greatest length, a greatest length written where no text is handed back, a greatest length of 0 or over the limit, an array handed back, steps of 0 or over the limit, two of the same name, nine of them) is rejected; steps raised beyond what the probe's budget holds, `max` lowered below the text given, or the greatest length of the text handed back raised beyond what the steps for scanning it afterwards allow, is rejected; steps lowered, `max` widened, or a guarantee removed that the program does not rely on, gives a different probe that keeps the rules, and it is admitted with the bound following that number; marking a function of a sample check or fix as an axiom is rejected, and no package can be made from it. The same goes for loop invariants: stated a little tighter or a little looser, a coefficient changed, the loop variable dropped, what it rests on removed or replaced by a relation that does not exist or by the invariant itself, moved to another expression, an extra one carried that nothing uses, one repeated, the reason that it still holds after an assignment removed, moved or made to show something else, the reason for one arm of a branch missing, the package version changed to an older one. All rejected. An invariant with both sides multiplied by 2 says the same thing and is admitted, with the bound unchanged to the step. Reasons the front end would never hand out were tried as well: the invariants and reasons of one program put unchanged onto another that differs by one sign and cannot keep them, and Chitin rejects it. The same for looking at text byte by byte: removing the reason for the index, moving it, making it say something else, making its multiplier 0 or carrying it twice; putting the text into a mutable variable or giving the variable another type; fixing the index at a number of 1 or more, or attaching it to a different piece of text; loosening the length test by one byte; lowering the budget by one step; marking the package as an earlier version; dropping the bit for bytes from the feature bits or adding a bit that is not known: all rejected. An index fixed at 0, or a shorter cut, is a different well-behaved program and is admitted (and so is adding the bit for "relations count mutable variables" together with an empty table of invariants); a cut as long as the original makes later scans of it count at the original's length, the old budget is no longer enough, and it is rejected. A type parameter put into the core representation is rejected by Chitin at the type layer. And for types of your own (S23): emptying the table of types, dropping an entry, swapping two, carrying one that is not used, carrying one twice; changing a definition in the table (one case more or fewer, another type or order of members, one member more) while the places that use it stay as they were; saying another case, another type or one value fewer where a value is made; taking member number something else; changing the case in a pattern or leaving out one of its members; giving a variable another type of your own; in a `match`, copying one arm over another; dropping the bit for types from the feature bits or marking the package as an earlier version: all rejected. Taking another member whose type happens to be the same passes the type layer, but its range is different, and the budget layer rejects it. A type that mentions one placed after it, or itself, or that has a finding, a receipt, a sequence or an array as a member cannot even be built in the core representation, and a package that says so cannot be read. The names of types, variants and members are nowhere in the package. And for buffers (S24): removing any one of the reasons that say "not yet full", "the index taken is inside" or "the index changed is inside", moving it, making it say something else, setting its multiplier to 0; not counting mutable variables in the relations; one byte less of memory, one step less; putting the buffer in an immutable variable; giving it another type (a `max` too small to hold what is added, a `max` of 0, one more than the limit, members that are text, findings or arrays); removing the declaration, writing it twice, moving it after a use, starting it non-empty; adding one member more or one fewer; adding to a variable that is not a buffer, or a value that is not of the member type; an index changed or taken that is one too large or negative; replacing the whole buffer, using it whole as a value, adding it whole to itself, walking it directly: all rejected. A larger `max`, or one that holds exactly what is added, is a different well-behaved probe and is admitted, with the steps unchanged and the memory following the `max`. An array in a check turned into the shape of a buffer is rejected by Chitin at the type layer, and cannot be packed either. The same for functions that call themselves (S25): naming another parameter as the depth, widening its range above 64 or below 0, a call to itself that does not lower the depth, lowers it by 0 or raises it, removing the depth and the number of calls altogether, a number of calls of 0 or over the limit, one call more (the steps no longer fit), a value after `else` of another type, or a variable, or a number that does not keep `ensures`, removing the test of the depth in front, moving it into a check: all rejected. One call fewer is a different well-behaved probe and is admitted, with the steps lower by exactly one run. The same for lending a buffer (S26): lending one twice, lending a shorter one, lending something that is not a buffer, lending the function's own parameter, taking it whole instead of lending it, lending it where an integer is expected, putting the loan into a variable or writing it as a statement of its own, lending before the declaration; not saying in the head that the parameter is borrowed, saying so of another one, taking the contract away, giving the parameter another length, making it immutable: all rejected; and so is testing "not full yet", lending the buffer and then adding to it. The same for writing out: one buffer too few, one too many, five or more, taking no text at all, giving the buffer another kind of member, putting it in an immutable variable, putting -1 or 256 into a buffer of bytes, `Byte` as the type of a variable or of the result, moving it into a check: all rejected; 0 and 255 are admitted.
- **Random differential testing** (rerun after adding lending and writing out; like buffers and functions that call themselves they exist only in probes, so the programs of the first tests are the same ones as before, and what changed is the last test, the one for probes): of two million random programs, for the 1.11 million the front end admits (670 thousand with functions, 250 thousand having a function with a contract, 670 thousand carrying reasons, 690 thousand using arrays, 520 thousand of those with an index that only a reason gets through; 660 thousand looking at text byte by byte, 150 thousand of those with no array and a byte index that only a reason gets through; 640 thousand defining types of their own, 210 thousand of those with no other feature bit set in the package; 130 thousand being fixes; 180 thousand whose relations count mutable variables, 150 thousand of those carrying loop invariants and 75 thousand with an invariant that a reason carries across an assignment), Chitin independently computes exactly the same steps and bytes and rejects a budget that is one step short; the 880 thousand the front end rejects (480 thousand having a function with a contract, 180 thousand with a relation in a contract, since a contract written at random mostly does not hold; 680 thousand using arrays, 750 thousand looking at text byte by byte, 570 thousand defining types of their own), Chitin rejects too. 3.02 million real executions (390 thousand of them executions of fixes): none over the bound, none reaching a "should not happen" case (an index out of range, acting on a file outside the contract, taking the same action twice, receipts in the conclusion that do not match the changes made, and a value made that does not fit the type table all count, and there was not a single one), 21 thousand spending exactly the bound. Each admitted program that carries reasons then has its reasons damaged at random a few times (one removed, one moved to another expression, a multiplier changed, one made to show something else, and so on) and is handed to both sides: of 2.53 million such attempts (330 thousand of them damaging an invariant: stated looser or tighter, a coefficient changed, hung somewhere else, what it rests on changed), both sides rejected 2.21 million; both still admitted 320 thousand, where the damaged reason happened to be another correct one, with the same computed bound and real execution within it; and in no attempt did one side admit while the other rejected. A second test is for modules: among the same two million, 1.67 million have their functions and types spread at random over one to three modules and are compared with the copy that keeps everything in the program's file. Admitted or rejected, the layer that rejects, and the computed bounds are the same; the 860 thousand admitted both ways were executed 1.53 million times each way, with the same findings and the same step counts. Fixes have an account of their own: the 130 thousand admitted fixes (together with those still admitted after their reasons were damaged) were executed 390 thousand times, each time handed first to the entry that executes checks, which ran not one step, and then to the entry that executes fixes. 91 thousand concluded "changed", every one of them really leaving a change (12 thousand leaving two or more; 53 thousand changes left were removed privileged bits). Before receipts, two thirds of the executions that said "changed" had in fact left nothing; such a program can no longer be written. "Nothing to change" and "could not change" came to 130 thousand each; "could not change, put back" to 46 thousand, each of them having done something and then put it back. Every execution was checked: the changes that stay are all on files named in the contract, all different, of the kind the contract states, with only those bits gone and no other file changed; when the conclusion is not "changed", everything is exactly as before execution; and after undoing with the credentials it is exactly as before as well. Each admitted fix then has the accounting of its receipts damaged at random a few times (handed to another conclusion, not accounted for, accounted for twice, another variable put in its place, and so on) and is handed to both sides: 400 thousand attempts, rejected by both every time. A further test is for generics (S16; since S17 the generic functions made include ones with the bound that compare for equality): of the same two million, 1.19 million use generic functions, and each is compared with a copy in which every instance is written out by hand. Admitted or rejected is the same; for the 540 thousand admitted both ways (200 thousand of them with contracts) the packages are identical byte for byte, and the 470 thousand that were run once each way gave the same findings and step counts. The last test is for axioms (S16; since S17 three of the eight axioms hand back text): another two million probes were made, 1.4 million of them using axioms (520 thousand admitted, 880 thousand rejected); the front end and Chitin agree on admitting or rejecting and on the computed bounds, a budget one step short is rejected, and an axiom stated one step dearer never lowers the worst case. The admitted ones were really called 3.55 million times with the axioms supplied by the test: supplied as stated, the steps spent never exceeded the bound; two axioms deliberately break their own guarantees (one hands back a number outside its range, one hands back text longer than it said), which was noticed 73 thousand times, each time stopping on the spot; supplying no axioms at all, and supplying a value of the wrong kind, were tried 940 thousand times each and also stopped on the spot with no result. These two million probes have buffers too (S24): 420 thousand of the admitted ones use a buffer, 280 thousand of them passing only because of the reasons for adding or changing a member; 660 thousand of the rejected ones use one, since a randomly written addition mostly cannot show that the buffer is not full. The admitted probes also have the reasons they carry damaged at random a few times and are handed to both sides (the two kinds that say "not yet full" and "the index changed is inside" among them): 1.94 million attempts, both sides rejecting 1.73 million and both still admitting 210 thousand, and in no attempt did one side admit while the other rejected. Functions that call themselves are in these two million probes as well (S25): 61 thousand of the admitted ones have one and 270 thousand of the rejected ones; with the depth and the number of runs taken away from an admitted one Chitin always rejects it, and allowing one run more never lowers the worst case. Lending and writing out are in there too (S26): 82 thousand of the admitted ones have a function that takes a buffer and 250 thousand write into buffers supplied from outside; of the rejected ones 310 thousand and 350 thousand. The everyday test run uses three thousand programs.
- **Checks made when connecting the forge**: the six old-format checks and their Wye versions agree in 219 staged environments (the only intended differences are symbolic links and directories, where Wye says "cannot check"). A 32-question evaluation (26 that should be written, 20 of which the old format cannot express; 6 that should be declined) was given to a real model; after the prompt was finalised it was run three times, 96 of 96 correct, 1.07 attempts on average. After the model was taught functions the set grew to 34 questions (28 that should be written, 22 of which the old format cannot express) and the prompt changed in two places; finalised again, it was run five times: 169 of 170 correct, 1.2 attempts on average, and about ten of the 28 tools in each run used functions. The one miss was a function the model got wrong: it passed all four layers and gave the wrong finding. Later the model was given a library of functions that had been read (section 7); on the same 34 questions, finalised again and run five times: 168 of 170 correct, 1.1 attempts on average, and about ten of the 28 tools in each run used the library. Of the two misses, one was again a function of the model's own that cut a line in the wrong place, and one reported "cannot check" where a directory simply did not exist. We wrote the questions and tuned the prompt against them, so this is not an outside result. On our own servers, the findings of 5 tools agree item by item with what ordinary commands show; later, for one tool with a function, the findings on each server agree as well; and later still, the same for one tool that uses a library function.
- **No crashes**: 36 shapes nested to the limit (three of them are functions calling one another in a chain, one with contracts, one without and one generic; one needs relations between variables, so the front end has to find reasons; one is a counter changed at the innermost of loops nested one inside the other, where every level needs an invariant of its own; two are arrays: an index inside an index, and a block inside a member of an array; one looks at text byte by byte: a condition inside a condition, each level testing the length before taking a byte; three are types of your own: making a value around taking a member around making a value, a few dozen types each holding the one before and a single fully nested pattern taking them apart, and the same nesting with one case missing from the `match`; one is a buffer: holding one buffer, level inside level of "if it is not full add one more, then enter a loop", and member 0 taken at the innermost, where every addition has to carry the reasons that the invariant of every enclosing level still holds after it; one is a function that calls itself: a body nested a few dozen levels, calling itself forty-four levels down; one lends a buffer: functions calling one another in a chain, passing the same buffer on until the innermost one adds to it; two are fixes: one with its action at the innermost level, one that carries a receipt in level by level and accounts for it at the innermost) complete all four layers, packaging, Chitin and execution on a quarter-size stack; a hand-assembled package nested a hundred thousand levels deep is rejected cleanly. Sixteen modules with five hundred and eleven functions in a single chain (the longest that can be read in) are put in order on a quarter-size stack as well.
- **The machine code has been compared with the interpreter** (S20–S27, 4.10): 70 probes written by hand or from the examples and 45,004 made at random (nearly twenty-five thousand using axioms, over thirty-three thousand using buffers, over five thousand with a function that calls itself, nearly twenty thousand writing into buffers supplied from outside), 2,522,765 calls, each with the texts placed between pages that cannot be touched, once at each end, every result the same, the stack never deeper than the computed limit, and no word of the frame left uncleared; of the nearly sixty thousand random probes that actually ran, over forty-three thousand look at text byte by byte, over thirty-seven thousand define types of their own, over twenty-eight thousand use buffers, over four thousand have a function that calls itself, nearly twenty thousand lend a buffer or write out, and over a thousand use all five; the functions behind axioms were called by the machine code 3,127,452 times, and in the 31,777 calls where a guarantee was broken both sides stopped; on real Linux the programs it produced were run 10,108 times, programs made from random probes were run another 8,931 times, and the GNU linker joined the `.o` it produced to other code (with the functions outside connected for the probes that use axioms). A probe in real use was produced both ways and fed more than sixty thousand lines of log without one line differing. The everyday tests compare a little over a hundred and forty thousand calls.
- About 46,800 lines of Rust (including comments and blank lines), 345 tests (7 of them run only on Linux with GNU `as`, `ld` and `objdump`).

```bash
cargo test                                         # all tests
cargo clippy --workspace --all-targets             # should be clean
cargo wye check examples                           # syntax + types + permissions + budget, every .wye in the directory
cargo wye check examples/modules                   # four modules (functions with contracts are checked on the spot) and four checks that use them
cargo wye check --card examples/07_ssh_password_login.wye     # print the card: what it can touch, what it can say, the worst-case cost
cargo wye check --policy examples/sample.policy examples      # also check that the contracts are within this policy
cargo wye check --core examples/07_ssh_password_login.wye     # print the core representation
cargo wye check --json crates/wye-bounds/tests/bad            # one line of JSON per file: layer, line, column, message, hint
cargo wye build examples/05_port_listening.wye -o port.wyep   # make a package
cargo wye rust examples/probes/auth_line.wye -o auth_line.rs  # write a probe as Rust
cargo wye native examples/probes/passwd_line.wye -o passwd_line.o --layout   # write a probe straight to machine code: a file for a linker
cargo wye native examples/probes/passwd_line.wye --exe -o passwd_line        # or a Linux program that runs by itself
cargo wye native examples/probes/allow_line.wye -o allow_line.o --layout     # with an axiom: prints what the function outside is given and hands back
cargo wye trust examples/probes/allow_line.wye                # the trusted base: what is checked, what is taken on trust (axioms are listed there)
printf 'port 23 any telnetd\n' > facts.txt
cargo run -q -p chitin-run -- run --sandbox facts.txt port.wyep     # check, then execute in a staged environment
cargo wye check --card examples/fixes/crontab_world_writable.wye    # the card of a fix: what it changes, how it is undone
cargo wye build examples/fixes/crontab_world_writable.wye -o fix.wyep
printf 'mode /etc/crontab 0666\n' > facts.txt
cargo run -q -p chitin-run -- fix --sandbox facts.txt fix.wyep      # check, then execute the fix in a staged environment and print the credential for undoing

WYE_RANDOM=2000000 cargo test --release -p chitin-run --test random -- --nocapture   # more random differential testing
WYE_RANDOM=1500 cargo test --release -p wye-rust --test same -- --nocapture          # more comparison of generated Rust with the interpreter
WYE_RANDOM=100000 cargo test --release -p wye-native --test same -- --nocapture      # more comparison of the machine code with the interpreter
```

**Real problems found along the way**, recorded because they show where mistakes are easy:

- In an unoptimised build, 60 levels of parentheses overflowed the 1 MB stack of the Windows main thread. Every layer now runs on a stack of its own.
- Types had no size limit: each line of `let b = (a, a, a, a, a, a, a, a);` made the type eight times larger and ten lines exhausted memory. A type now has at most 256 parts and 64 levels.
- Storing a sequence of cut pieces in a variable and walking it repeatedly was charged for the cutting only once, so the rescans were free. Each walk is now charged again.
- The step limit of the exhaustiveness check was per `match`, so many `match`es together had no limit. The whole program now shares one.
- Statically linked with musl, the standard library silently drops the "point at, do not open" flag, and a named pipe then blocks forever. It only showed when the tests were run on real Linux.
- A `match` arm written as `{ … }` followed by an arm starting with `(` was read as "call this block"; one starting with `-` was read as a subtraction. We ran into it writing the first probes, and the syntax now follows the rule for statements.
- Text returned by a function from inside a loop did not remember where it had been cut from, so the caller had to assume that every round might receive the whole text, and a linear program was computed as quadratic (too high, not too low). It showed when the first example with functions could not fit any budget; fixed on both sides, front end and Chitin.

Known loose ends:

- **Directory listing is one level only**: no subdirectories, at most 256 names per call. "Is there a file of some kind anywhere under /var/www" still cannot be checked.
- **Chitin is not formally verified.** It relies on being small, on two independent implementations agreeing, and on tests. It has not been audited by anyone outside the project.
- **The range analysis is conservative**, and rejects some programs that cannot go wrong: a mutable variable has one range regardless of order (`let mut x = 1; x *= 2; x *= 2;` does not pass), counters feeding counters go three deep at most, and the branch where an "or" holds is not narrowed. The diagnostics give a way to rewrite.
- **The search for reasons is plain** (4.3). Only linear expressions; division, remainder and products of two variables are not recorded. Not finding a reason does not mean the program is wrong: the diagnostic is the same sentence as with ranges alone, and so is the way to rewrite: pin the number first, or split the condition.
- **Loop invariants are of the simplest kind only** (S19, 4.3). One can only be a linear expression that is at most 0; the front end guesses it from the conditions next to assignments, when it cannot guess there is none, and there is nowhere for a person to write one. A relation about a mutable variable lasts until that variable is next assigned, and crossing an assignment takes a reason of its own; a branch is crossed arm by arm, with no knowledge of which path was taken (`if a { n += 1; }` and a later `if a { n -= 1; }` do not match up); a relation that holds again only in the next round cannot be said; an invariant of an outer loop whose variables are changed in an inner loop is out of force after the inner loop. The **range** of a mutable integer is still one for the whole program and is not narrowed by invariants: an invariant is used as a relation, only where ranges do not suffice.
- **A function's contract can only speak of ranges, lengths and linear relations.** What a returned text looks like cannot be written; neither can a relation that is not linear (`result == a * b`), or an "or". The range of the number handed back is fixed once from the contract and not narrowed by the arguments of a call: in `twice(twice(n))` the inner call receives 0 to 50, yet the outer one still sees the widest thing `twice` can hand back, 0 to 200, which fails its own `requires n <= 100`. With `ensures result == n + n` and the inner result put in a `let` (`let a = twice(n); twice(a)`) it passes; written without the name it still does not: a number without a name has nowhere to hang a relation. A text parameter is charged by the length actually given only when it is a plain `Str`; text passed inside an `Option` or a tuple is charged at the full `max`. A function without a contract is still recomputed at every call, and one called very often or nested very deep runs into "too large when expanded": give it a contract.
- **Arrays are small and rigid.** At most 256 members, unchanging once made, not nested, not passed to functions (a contract cannot say how long an array is); the kind held in a mutable variable that can be appended to is a buffer, and exists only in probes (see below). Walking an array is not shared out in the account: every round is charged for the longest member. Memory is computed on the high side from the `max` of the type, once for every place that mentions an array. A relation such as "these two arrays are equally long" has nowhere to be written.
- **Generics are only "one copy per type"** (S16). The only bound is `Eq` (S17), which takes only `Int`, `Str` and `Bool`: apart from passing a value of type `T` along, the most that can be done with it is comparing it for equality. `or`, `first` and `is` can be written, "the larger of two `T`s" cannot; a bound cannot be defined, and something held in an `Option` or a tuple cannot be compared as a whole. Arrays do not go into functions, so "is this value one of this group" still has to be written out one by one. A type parameter cannot be an array. Each type a function is used at is one more function, counted in the 32. The type cannot be spelled out at a call; when it cannot be read off, the argument has to be annotated first.
- **Axioms are taken on trust, and only probes can use them** (S16, 4.9). Nothing watches the steps an axiom states, whether it stops or what it touched; at run time only the value it hands back is compared. Of the text it hands back (S17) only the greatest length is known: every scan is charged at that length and not spread, which is expensive inside a loop; and in the generated Rust it can only be borrowed (cut from the text received, or written into the code), never newly made. Checks and fixes cannot use axioms: a node has no "outside code" to call, and should not have.
- **Fixes have two actions and are rigid** (S15, S18). All that can be done is to remove "writable by others" from a regular file, or its SUID and SGID bits; changing a line of configuration or stopping a service does not exist yet. Each action can be written in one place only and not in a loop, so "tighten every file under this directory" cannot be written. Receipts (4.8) establish that every change made is accounted for, not that it is accounted for rightly; a receipt can only sit in an immutable variable of the fix's body, it does not go into functions, tuples or arrays, and a fix can have at most 64 such variables; a fix keeps all of its changes or none, so "keep one and put the other back" cannot be written. "A receipt only for a change really made" and undoing rest on the program that executes the fix, not on the checker; the state before is kept in memory only, and if the process is killed half way the changes made stay while no credential is handed over. A credential for removed privileged bits is a licence to put SUID back, and credentials are not signed: a system using them must honour only those it recorded itself (`TRUSTED_BASE.en.md`).
- **Looking at text byte by byte has only the bare minimum** (S22, 4.1, 4.3, 4.4). An index can only follow an immutable text variable; there is no character type and no "n-th character", and a `substr` that would cut a character in half is `None`; text is still read-only and cannot be concatenated, so a new piece of text cannot be put together yet. Only the upper end of a text's length is known: **every index needs a test of the length**, a literal `"abc"` included. Going byte by byte is not amortised: a byte loop inside every line is "lines × the longest line", because the checker does not remember that the lines add up to no more than the file; the piece being looked at has to be limited, or the whole text walked once without cutting it into lines. A piece cut by `substr` whose length cannot be seen to be shorter than the original is scanned at the original's price. A mutable variable that remembers a position inside a loop is covered by a loop invariant only for uses inside the loop: using it as an index after the loop does not pass.
- **Types of your own are data and nothing more** (S23, 4.1). No type parameters (`Pair<T>` cannot be written; define one per member type), no methods, no `==`, no type that contains itself (no linked lists, no trees; in a probe the nodes can be laid out in a buffer and point at one another by index, S24), and no arrays, `FsError` or rows of the listener and process tables as members. A value never changes once made; changing one member means making the whole value again. The range of a member travels with the value, but an `if` cannot narrow a member and relations between members are not recorded: to pin one, or to use it against another number, take it out into a `let` first. An axiom can neither take nor hand back a type of your own. The names of types, variants and members are not in the package, so a diagnostic on a node can only say "type #0". Two types of the same name in two files are two types.
- **Buffers exist only in probes, and can do little** (S24, 4.1, 4.3). Checks and fixes cannot use them: they are not in the package format, and neither Chitin nor the interpreter on a node knows them. A buffer can only be appended to; nothing can be taken out, it cannot be emptied or shortened; it cannot be walked directly; it cannot be handed back whole as a result. What was put in is not remembered: a number taken out may be anything, and an index stored in a buffer has to be compared on the spot every time it is used. Only the simplest relations about the length are known: after filling a buffer by counting rounds, only "at most this many" is known, not "exactly this many"; walking by index while adding needs the length recorded in a `let` first; after a branch in which only one arm added, nothing is known about whether the buffer holds anything; `!=` does not count. Comparing texts one by one over a buffer is not amortised. Memory is booked as if full. In machine code the buffer sits whole on the stack and is cleared whole on every call: with a large `max` every call is slow, and the calling program must have that much stack. In the interpreter the memory really used is still the same fixed multiple of the account; the layout was not changed because there are more members (`TRUSTED_BASE.en.md`).
- **A buffer is lent for one call only, and a function cannot say how many it added** (S26, 4.1, 4.7). The `max` must be exactly the same at both ends: a `put` written for a buffer of 1M cannot take one of 4K, and `max` cannot be a type parameter either, so there is one copy for each size. `requires` and `ensures` cannot mention a buffer, so "room for three more" and "exactly one was added" cannot be written: the function tests for itself, and after the call "not full yet" has to be looked at again. At most 4 buffers to write out to, each of at most 1,048,576 members; the size is fixed by the type and cannot follow the length of the input: the "it is full" in `tokens` can in fact never be reached for the lengths it takes, and the checker cannot see that. Whether the bytes written are UTF-8 is not checked. With an `Err`, what was half written is still there.
- **Functions that call themselves can do little, and their account is loose** (S25, 4.1, 4.4). Probes only; a function can only call itself, and two that call each other have to be written as one; not for generic functions; at most 64 levels. The depth position accepts one form only, `depth - number`. The worst case is "the most times × the worst case of one run", often two orders of magnitude above what is really spent: the checker does not know that the deep runs are short, nor that the number of runs never exceeds the length of the text. What a call to itself hands back is known by its type alone, so positions and numbers are compared again every time and text is not amortised.
- **The back end that goes straight to machine code is only a first version** (S20, S21, 4.10). Probes only; x86-64 only, and ELF only for the linker; no optimisation at all, every value going back to memory once computed, and slower than the generated Rust by the amounts given in 4.10 (within a factor of two for probes that read a line, about five times for one that calls itself). It has not been checked: nothing stands behind a wrong translation, and no Rust compiler looks at the result; all it rests on is the comparison with the interpreter. For probes that use axioms: an axiom that hands back text without taking any is not accepted; how much stack the function outside uses and whether it writes where it should not are beyond its control; and no program that runs by itself (`--exe`) can be produced. In a program that runs by itself the buffers written out hold 512 MB at most all together; every call first clears the whole frame to zero, and the larger the frame the slower the call.
- **Modules only put functions in another file.** There is no visibility (every function of a module can be imported), no versions and no package management; the command line looks for modules in the same directory only. When a module changes, the programs that use it change with it, and a module file has no fingerprint of its own: what counts is the package that comes out and the card printed from it, not the source files.
- The items listed in `TRUSTED_BASE.en.md`.

Next: stage three has begun. Our own back end has a first version (4.10), it can produce probes that use axioms, and a probe in real use has been run side by side with the generated Rust (they agree; the one in use has not been replaced); text can now be looked at byte by byte (S22), a program can define data types of its own (S23), there are buffers that can be added to (S24, for probes only to begin with), there is recursion with a limit (S25, also for probes only), and a buffer can be lent to a function and a probe can hand out newly made bytes (S26, probes only as well). With that, the things needed to write its own front end in it all have a first version. The back end has now caught up as well (S27). Further on, the lexer, the parser and the four layers of checking rewritten in Wye piece by piece, each compared item by item with the present one; and finally letting it compile itself. These have been put in order and not yet done. Everything planned for stage two has a first version, and nobody outside the project has audited it; having it audited is still open. Four of the loose ends above have been tightened: the two that need no change on the nodes (the bound on type parameters, text from axioms), "a value used exactly once" together with a second action, and loop invariants. More kinds of action have to be added one at a time: for each, what the state before is and how it is put back must be clear first.
