# Trusted base (first version, 2026-12-22; lines recounted 2026-12-24)

> This is a translation. The Chinese [TRUSTED_BASE.md](TRUSTED_BASE.md) is the original; if the two disagree, the Chinese one is right.

For "stays within its permissions, stops, stays within its budget" to hold, the things below have to be trusted, and only these. Line counts exclude blank lines, comments and tests.

## What we wrote

| Part | Lines | What it is trusted for |
|---|---|---|
| `wye-core`: `ty` `ir` `stdlib` `rules` `cost` `walk` `pack` `expand` | about 1,550 | What is read from a package is the program the signature covered; the standard-library table has no function that can write, use the network or run a command; the price table does not undercharge; with every function call expanded, the size and depth of a program are bounded, and so is the number of expressions walked in checking one program |
| `chitin`: `types` `cover` `perms` `bounds` `proof` | about 1,880 | An admitted program is well typed, uses only the permissions in its contract, and in the worst case does not exceed the budget in its contract; functions take and return data only, do not touch the system and do not recurse; the account computed for a function from its contract is no less than what the function really spends, and the arguments at every call meet its contract; where ranges alone do not suffice, the bound computed from the reasons a program carries is no lower than the real one: a reason can make a bound computable, it cannot make it wrong |
| `chitin-run`: `eval` `value` | about 710 | It does what the program says and counts by the price table; it stops at the budget; the words of a finding come only from the program |
| `chitin-run`: `system` `linux` | about 260 | The file named in the contract is the file that is read; a directory named there means exactly the one level below it, with nothing left out; read-only |
| `chitin-run`: command line | about 170 | Trusted only when the `chitin` command is used directly. Not used when embedded in another program |

About 4,700 lines in all (with the two `lib.rs`); functions (2026-12-23) added about three hundred, contracts on functions (2026-12-24) another two hundred and fifty, and relations between variables (the same day) nearly five hundred more. The aim was "small enough to read line by line": it can be read through, though not in one sitting. The longest piece is `bounds.rs` (1,120 lines), and a mistake there has the mildest consequence: the interpreter still stops at the budget.

Contracts on functions (`README.en.md` 4.1, 4.4) were added on the checking side only: not a line of the interpreter changed, nothing about a contract is checked at run time, and execution takes the same path as without one. So a mistake in checking contracts has the same kind of consequence as a mistake elsewhere in `bounds.rs`: a bound that is too low and a check cut off on a node. It cannot give a program a new permission. One ordering inside Chitin must not be swapped: when a function is checked by itself, "the text it holds is at most the `max` on its parameters and the literals written in it" is taken as given, and that rests on the permission layer having already refused any function that touches the system.

Relations between variables (`README.en.md` 4.3) were also added on the checking side only; not a line of the interpreter changed. Two things in Chitin have to be trusted: that every relation in the pile it keeps from the program is true (a condition counts only in the branch where it holds, only immutable variables are recorded, and a relation is dropped when its stretch of code ends); and that the few steps of arithmetic done with a reason are right (`proof.rs`, 130 lines). **The code that finds reasons does not have to be trusted**: it is in the front end (`linear.rs` in `wye-bounds`), Chitin checks every reason from scratch, and with a wrong reason Chitin cannot compute a bound and the program is rejected. This is the first time the trusted base uses "something supplied by someone else, used only after checking"; until now every number Chitin used was one it recomputed. A mistake in that checking still has the same kind of consequence as a mistake elsewhere in `bounds.rs`: a bound that is too low and a check cut off on a node, or an arithmetic overflow at run time, caught by the checked operations and reported as "cannot check". It cannot give a program a new permission.

A program that uses probes (`README.en.md` 4.7) additionally trusts `wye-rust`, about 320 lines: it translates probes admitted by Chitin into Rust, and there is no second line behind a wrong translation; it relies on call-by-call comparison with the interpreter. The fifty-odd lines of `runtime.rs` deserve a careful look: that the loop cutting text into pieces stops is the premise for the generated code stopping. Probes do not go through the interpreter, and steps are not counted at run time. Checks do not take this path, and it is not present on nodes.

There is exactly one `unsafe`: `linux.rs` calls the system's `open` directly (the reason is written above that function). `unsafe` is forbidden in `wye-core` and `chitin`.

## What others wrote

- The Rust compiler and standard library (currently 1.95.0), musl, the linker. Third-party dependencies: none.
- The Linux kernel: `O_PATH | O_NOFOLLOW` and `/proc/self/fd/N` tell the truth. `/proc` must be mounted on the node.
- The processor and hardware.

## The system that uses it

- The code that verifies signatures, and the trust-root key. Chitin only decides whether a program keeps its contract, not who supplied the program.
- The code that collects the listener and process tables: the interpreter does not scan for itself and takes what it is given; honeypot ports are marked by that code too.
- The policy: which files checks may look at.

## What does not have to be trusted

The model that writes programs; the front end (`wye-syntax`, `wye-types`, `wye-perms`, `wye-bounds`, the `wye` command line), including the part that finds reasons; anywhere the package passes through on the way. The card is printed by the front end, so **the card read before signing must be printed on a machine you trust**; on a node, `chitin check` reads the contract back once more.

Modules are on this side too. Imported functions are linked into the program by the front end; what Chitin sees is the package after linking, which has no modules in it and no function names. Adding modules (2026-12-23) did not add a line to the table above. If someone changes a module file, the worst that happens is that a different program comes out, and that program still has to get past Chitin, with a card printed from it. One of the random tests looks at exactly this: for 740 thousand random programs, written once with their functions spread over modules and once with everything in one file, the two are admitted or rejected alike and come out with the same bounds, and for those admitted both ways, 760 thousand executions of each give the same findings and step counts.

## Known holes

- **No formal verification, no outside audit.** The evidence is: two independent implementations agree on two million random programs; changing any one thing in an admitted program gets it rejected; 3.85 million real executions never exceeded the bound (the four earlier versions, before relations between variables, before contracts on functions, before functions and before directory listing, had another 4.45 million, 4.69 million, 4.8 million and 5.4 million); and with the reasons carried by programs damaged at random two million times, the two implementations never once disagreed.
- **The two implementations share `wye-core`.** A mistake there (the price table undercharging for something, say) cannot be found by differential testing.
- **If a rule itself is wrong, both implementations are wrong together.** The rules are in section 4 of `README.en.md` and have to be read by people.
- **The contracts of functions are not on the card.** The card says what the whole program can touch, what it can say and how much it can cost at most; those three are checked with the functions included, and no contract can change them. The contracts themselves (`max`, `requires`, `ensures`) can only be seen in the source. The same goes for relations written in a contract: they are not premises taken on trust but checked, those in `requires` at every call and those in `ensures` inside the function, so their absence from the card cannot change those three either. The reasons a program carries are not on the card either.
- **Whoever reads the source has to read the modules too.** The card says what the linked program can touch, what it can say and how much it can cost at most, and a module cannot change those three. Whether the program checks the right thing is not the card's business; when a function lives in a module, the module file has to be read as well. A module file has no fingerprint of its own and no version.
- **Hard links are not stopped.** Someone who can place a hard link to another file at the location named in the contract gets that file's content read. Someone able to do that can usually read the file directly already; and the content does not appear in findings.
- **Files under `/proc` and `/sys` count as regular files.** Whether they may be looked at is for policy; the language does not stop it.
- **Time is not sealed.** Steps are bounded, but a slow disk or a hung network file system can make a read wait a long time, and the interpreter has no timer of its own.
- **What several checks can carry out together is not the language's concern** (`README.en.md` section 6).
- Run only on x86-64 Linux. Not tried on aarch64 (the value of `O_NOFOLLOW` is written down, never run).
