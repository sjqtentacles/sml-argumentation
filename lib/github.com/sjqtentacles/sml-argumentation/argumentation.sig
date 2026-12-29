(* argumentation.sig

   Dung abstract argumentation frameworks (AFs) in pure Standard ML, with two
   independent engines for computing extensions that must agree:

     - a direct labelling / fixpoint engine, and
     - a SAT-encoding engine that delegates enumeration to the vendored
       sml-sat DPLL solver (completeness and stability are encoded as CNF,
       and all models are enumerated with a blocking-clause loop).

   An abstract argumentation framework is a directed graph: a set of arguments
   and an attack relation.  An argument `a` attacks `b` when `(a,b)` is in the
   attack relation.  The standard Dung semantics are computed:

       grounded   the least complete extension (unique, skeptical)
       complete   admissible sets equal to their own defended set
       preferred  maximal (subset-inclusion) complete extensions
       stable     conflict-free sets attacking every argument outside them

   An extension is returned as a SORTED, de-duplicated list of argument names,
   and a set of extensions as a sorted list of such lists, so the output is
   canonical and byte-identical under MLton and Poly/ML.

   No FFI, threads, clock or randomness: deterministic on both compilers.
*)

signature ARGUMENTATION =
sig
  (* An AF: a list of argument names and a list of (attacker, target) pairs.
     Argument names are arbitrary strings; attacks referencing unknown args
     are ignored, also in a record built without `mkAF`. *)
  type af = { args : string list, attacks : (string * string) list }

  datatype label = In | Out | Undec

  (* the queried argument is not in the framework *)
  exception Arg of string

  (* normalise: sort + dedup args, drop dangling attacks *)
  val mkAF : string list -> (string * string) list -> af

  (* the arguments attacked BY a set S *)
  val attackedBy : af -> string list -> string list
  (* the arguments that attack some member of S *)
  val attackersOf : af -> string list -> string list

  (* S is conflict-free: no member attacks another member *)
  val conflictFree : af -> string list -> bool
  (* S defends a: every attacker of a is attacked by S.  Raises Arg a if a is
     not an argument. *)
  val defends : af -> string list -> string -> bool
  (* the characteristic function F(S) = { a | S defends a } *)
  val characteristic : af -> string list -> string list
  (* S is admissible: conflict-free and defends all its members *)
  val admissible : af -> string list -> bool

  (* ------------------------------------------------------------------ engine A: labelling/fixpoint *)
  structure Label :
  sig
    (* grounded extension via least fixpoint of the characteristic function *)
    val grounded  : af -> string list
    val complete  : af -> string list list
    val preferred : af -> string list list
    val stable    : af -> string list list
  end

  (* ------------------------------------------------------------------ engine B: SAT encoding *)
  structure Sat :
  sig
    val grounded  : af -> string list
    val complete  : af -> string list list
    val preferred : af -> string list list
    val stable    : af -> string list list
  end

  (* ------------------------------------------------------------------ combined / cross-checked *)
  datatype semantics = Grounded | Complete | Preferred | Stable

  (* runs both engines; raises Disagree if the extension sets differ. *)
  exception Disagree of string
  val extensions : semantics -> af -> string list list

  (* the (unique) grounded extension *)
  val grounded : af -> string list

  (* acceptance under a semantics.  Both raise Arg a if a is not an argument. *)
  val credulous : semantics -> af -> string -> bool   (* in SOME extension *)
  val skeptical : semantics -> af -> string -> bool   (* in EVERY extension *)
end
