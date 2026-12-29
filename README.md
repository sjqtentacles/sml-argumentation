# sml-argumentation

[![CI](https://github.com/sjqtentacles/sml-argumentation/actions/workflows/ci.yml/badge.svg)](https://github.com/sjqtentacles/sml-argumentation/actions/workflows/ci.yml)

A **Dung abstract argumentation** library in pure Standard ML: grounded,
complete, preferred, and stable extensions of an argumentation framework,
computed by **two independent engines that must agree** —

- a direct **labelling / fixpoint** engine, and
- a **SAT-encoding** engine that encodes complete and stable extensions as CNF
  and enumerates every model with a blocking-clause loop over the vendored
  [`sml-sat`](https://github.com/sjqtentacles/sml-sat) DPLL solver.

The combined `extensions` entry point runs both engines and raises `Disagree`
if their (sorted, canonical) extension sets ever differ, so every result is
cross-checked.

No FFI, no threads, no clock, no randomness: deterministic and byte-identical
under **MLton** and **Poly/ML**.

## Abstract argumentation frameworks

An *argumentation framework* (AF) is a directed graph `(Args, Attacks)`: a set
of arguments and an *attack* relation. Argument `a` **attacks** `b` when
`(a, b)` is in `Attacks`. For a set `S` of arguments:

- **conflict-free**: no `a, b` in `S` with `(a, b)` in `Attacks`.
- `S` **defends** `a`: every attacker of `a` is itself attacked by `S`.
- **characteristic function** `F(S) = { a | S defends a }`.
- **admissible**: conflict-free and `S ⊆ F(S)`.

The standard Dung **semantics**:

| Semantics   | Definition                                                       |
|-------------|------------------------------------------------------------------|
| `grounded`  | the least complete extension = least fixpoint of `F` from `{}` (unique, skeptical) |
| `complete`  | admissible sets `S` with `S = F(S)`                              |
| `preferred` | the subset-maximal complete (equivalently maximal admissible) sets |
| `stable`    | conflict-free `S` that attack every argument outside `S`         |

An extension is returned as a **sorted, de-duplicated** list of argument
names, and a set of extensions as a sorted list of such lists, so output is
canonical and comparable between the two engines.

## Types

```sml
type af = { args : string list, attacks : (string * string) list }

datatype label = In | Out | Undec
datatype semantics = Grounded | Complete | Preferred | Stable

exception Arg of string
exception Disagree of string
```

## API

```sml
structure Argumentation : sig
  type af = { args : string list, attacks : (string * string) list }
  datatype label = In | Out | Undec
  datatype semantics = Grounded | Complete | Preferred | Stable
  exception Arg of string
  exception Disagree of string

  (* normalise: sort + dedup args, drop dangling attacks *)
  val mkAF : string list -> (string * string) list -> af

  (* relation queries / Dung predicates *)
  val attackedBy     : af -> string list -> string list
  val attackersOf    : af -> string list -> string list
  val conflictFree   : af -> string list -> bool
  val defends        : af -> string list -> string -> bool
  val characteristic : af -> string list -> string list
  val admissible     : af -> string list -> bool

  (* engine A: direct labelling / fixpoint *)
  structure Label : sig
    val grounded  : af -> string list
    val complete  : af -> string list list
    val preferred : af -> string list list
    val stable    : af -> string list list
  end

  (* engine B: SAT encoding via the vendored sml-sat DPLL solver *)
  structure Sat : sig
    val grounded  : af -> string list
    val complete  : af -> string list list
    val preferred : af -> string list list
    val stable    : af -> string list list
  end

  (* combined: runs both engines, raises Disagree on mismatch *)
  val extensions : semantics -> af -> string list list
  val grounded   : af -> string list
  val credulous  : semantics -> af -> string -> bool   (* in SOME extension  *)
  val skeptical  : semantics -> af -> string -> bool   (* in EVERY extension *)
end
```

`credulous`/`skeptical` are computed over the cross-checked `extensions`. When
a semantics admits **no** extensions (e.g. `stable` on an odd cycle),
`skeptical` is **vacuously true** and `credulous` is false. `credulous`,
`skeptical` and `defends` raise `Arg name` when `name` is not an argument of the
framework.

## Example

```sml
val chain = Argumentation.mkAF ["a","b","c"] [("a","b"),("b","c")]

val ["a","c"]   = Argumentation.grounded chain
val [["a","c"]] = Argumentation.extensions Argumentation.Preferred chain
val true        = Argumentation.skeptical Argumentation.Preferred chain "c"

val mutual = Argumentation.mkAF ["a","b"] [("a","b"),("b","a")]
val [["a"],["b"]] = Argumentation.extensions Argumentation.Stable mutual
```

Running [`examples/demo.sml`](examples/demo.sml) with `make example` prints:

```
------------------------------------------------------------
1. Defense chain  a -> b -> c
------------------------------------------------------------
  AF = ({a,b,c}, {a->b, b->c})
    grounded : {a,c}
    complete : [{a,c}]
    preferred: [{a,c}]
    stable   : [{a,c}]
------------------------------------------------------------
2. Mutual attack  a <-> b
------------------------------------------------------------
  AF = ({a,b}, {a->b, b->a})
    grounded : {}
    complete : [{}, {a}, {b}]
    preferred: [{a}, {b}]
    stable   : [{a}, {b}]
------------------------------------------------------------
3. Acceptance queries (preferred semantics)
------------------------------------------------------------
  defense chain:
    credulous(a) = yes    skeptical(a) = yes
    credulous(b) = no    skeptical(b) = no
    credulous(c) = yes    skeptical(c) = yes
  mutual attack:
    credulous(a) = yes    skeptical(a) = no
------------------------------------------------------------
Done.
------------------------------------------------------------
```

## Build & test

Requires [MLton](http://mlton.org/) and/or [Poly/ML](https://polyml.org/).

```sh
make test        # build + run the suite under MLton
make test-poly   # run the suite under Poly/ML
make all-tests   # both
make example     # build + run the demo
make clean
```

## Installing with smlpkg

```sh
smlpkg add github.com/sjqtentacles/sml-argumentation
smlpkg sync
```

`sml-argumentation` vendors `sml-sat` under
`lib/github.com/sjqtentacles/sml-sat/` (a byte-identical copy of the upstream
library). Reference
`lib/github.com/sjqtentacles/sml-argumentation/sources.mlb` from your own
`.mlb` (MLton / MLKit), or feed it to `tools/polybuild` (Poly/ML).

## Layout

```
sml.pkg                                      smlpkg manifest (requires sml-sat)
Makefile                                     MLton + Poly/ML targets
.github/workflows/ci.yml                     CI: MLton + Poly/ML
lib/github.com/sjqtentacles/
  sml-argumentation/  argumentation.sig argumentation.sml sources.mlb
  sml-sat/            vendored DPLL SAT solver
examples/
  demo.sml      defense chain + mutual attack: extensions and acceptance
test/
  harness.sml / test.sml                     145 reference checks
  entry.sml / main.sml
tools/polybuild                              Poly/ML build wrapper
```

## Tests

145 deterministic checks across 13 sections:

- **Helpers**: `attackedBy`, `attackersOf`, `conflictFree`, `defends`,
  `characteristic`, `admissible` on small frameworks.
- **Empty AF**: grounded `{}`, complete/preferred/stable `[{}]`.
- **Single unattacked argument**: every semantics yields `{a}`.
- **Single self-attacker**: grounded/complete/preferred `[{}]`, no stable.
- **Two-argument mutual attack**: complete `[{}, {a}, {b}]`, preferred and
  stable `[{a}, {b}]`.
- **Three-cycle** `a→b→c→a`: only the empty complete/preferred extension, no
  stable extension (the classic odd cycle).
- **Defense chain** `a→b→c`: grounded `{a,c}`, the sole complete/preferred/
  stable extension.
- **grounded uniqueness**: `Label.grounded = Sat.grounded = grounded` on every
  framework.
- **Engine agreement** (flagship): `Label.<sem> = Sat.<sem>` and
  `extensions sem af` returns that common value (no `Disagree`) for all
  frameworks and all four semantics.
- **Acceptance**: credulous / skeptical queries, including the vacuous-truth
  case where a semantics has no extensions.
- **Unknown argument names**: `credulous`, `skeptical` and `defends` raise `Arg`.
- **Hand-built records**: an `af` written without `mkAF` gives the same answers.
- **CNF encodings**: both engines agree on every framework with 2 or 3
  arguments, and `Sat` handles 16 isolated arguments.

Run `make all-tests` to verify identical output under both compilers.

## License

MIT. See [LICENSE](LICENSE).
