(* argumentation.sml

   Dung abstract argumentation frameworks with two independent engines:

     - structure Label : a direct labelling / fixpoint engine.  The grounded
       extension is the least fixpoint of the characteristic function; the
       other semantics enumerate subsets of the (small) argument set and keep
       those satisfying the relevant predicate.

     - structure Sat : a SAT-encoding engine.  Complete and stable extensions
       are encoded as CNF, one variable per argument, and every model is
       enumerated with a blocking-clause loop over the vendored sml-sat DPLL
       solver.  None of the predicates used by Label appear here.

   The two engines compute over disjoint paths and must agree; `extensions`
   runs both and raises `Disagree` on any mismatch.

   Every extension is a SORTED, de-duplicated string list and every set of
   extensions is sorted, so output is canonical and byte-identical under
   MLton and Poly/ML.
*)

structure Argumentation :> ARGUMENTATION =
struct
  (* the vendored DPLL solver, aliased so the inner `structure Sat` below
     (the SAT-encoding engine) does not shadow it. *)
  structure DpllSat = Sat

  type af = { args : string list, attacks : (string * string) list }

  datatype label = In | Out | Undec

  exception Arg of string
  exception Disagree of string

  datatype semantics = Grounded | Complete | Preferred | Stable

  (* ------------------------------------------------------------------ sorted-set utilities over strings *)

  fun insStr (x, []) = [x]
    | insStr (x, y::ys) =
        (case String.compare (x, y) of
             LESS    => x :: y :: ys
           | EQUAL   => y :: ys
           | GREATER => y :: insStr (x, ys))

  (* sort + de-duplicate a string list into canonical order *)
  fun normStrs xs = List.foldr insStr [] xs

  fun memStr (x, xs) = List.exists (fn y => y = x) xs

  (* lexicographic compare on (assumed sorted) string lists *)
  fun cmpStrList ([], []) = EQUAL
    | cmpStrList ([], _)  = LESS
    | cmpStrList (_, [])  = GREATER
    | cmpStrList (x::xs, y::ys) =
        (case String.compare (x, y) of EQUAL => cmpStrList (xs, ys) | c => c)

  (* sort + de-duplicate a set of (already canonicalised) extensions *)
  fun normSet xss =
    let
      val each = List.map normStrs xss
      fun ins (x, []) = [x]
        | ins (x, y::ys) =
            (case cmpStrList (x, y) of
                 LESS    => x :: y :: ys
               | EQUAL   => y :: ys
               | GREATER => y :: ins (x, ys))
    in List.foldr ins [] each end

  (* subset test on sorted string lists *)
  fun subset (xs, ys) = List.all (fn x => memStr (x, ys)) xs

  fun setEq (xs, ys) = (cmpStrList (xs, ys) = EQUAL)

  (* ------------------------------------------------------------------ AF construction & relation queries *)

  fun mkAF args attacks =
    let
      val sargs = normStrs args
      val keep  = List.filter
                    (fn (a,b) => memStr (a, sargs) andalso memStr (b, sargs))
                    attacks
    in { args = sargs, attacks = keep } end

  (* `af` is a plain record, so a caller can build one without `mkAF`.  Every
     exported function normalises its argument first; the internal ones below
     assume that has been done. *)
  fun norm ({args, attacks} : af) = mkAF args attacks

  fun checkArg ({args, ...} : af) a = if memStr (a, args) then () else raise Arg a

  (* arguments attacked BY some member of S *)
  fun attackedBy ({attacks, ...} : af) s =
    normStrs (List.mapPartial
      (fn (a,b) => if memStr (a, s) then SOME b else NONE) attacks)

  (* arguments that attack some member of S *)
  fun attackersOf ({attacks, ...} : af) s =
    normStrs (List.mapPartial
      (fn (a,b) => if memStr (b, s) then SOME a else NONE) attacks)

  (* attackers of a single argument a *)
  fun attackersOfArg ({attacks, ...} : af) a =
    normStrs (List.mapPartial
      (fn (x,y) => if y = a then SOME x else NONE) attacks)

  (* S is conflict-free: no member attacks another member *)
  fun conflictFree ({attacks, ...} : af) s =
    not (List.exists (fn (a,b) => memStr (a, s) andalso memStr (b, s)) attacks)

  (* S defends a: every attacker of a is attacked by S *)
  fun defends af s a =
    let val atts = attackersOfArg af a
        val attackedByS = attackedBy af s
    in List.all (fn b => memStr (b, attackedByS)) atts end

  (* F(S) = { a in Args | S defends a } *)
  fun characteristic (af as {args, ...} : af) s =
    normStrs (List.filter (fn a => defends af s a) args)

  (* S is admissible: conflict-free and S subset of F(S) *)
  fun admissible af s =
    conflictFree af s
    andalso
    let val fs = characteristic af s
    in List.all (fn a => memStr (a, fs)) s end

  (* complete: admissible and S = F(S) *)
  fun isComplete af s =
    admissible af s andalso setEq (normStrs s, characteristic af s)

  (* stable: conflict-free and Args \ S all attacked by S *)
  fun isStable (af as {args, ...} : af) s =
    conflictFree af s
    andalso
    let val ss = normStrs s
        val attacked = attackedBy af s
        val outside = List.filter (fn a => not (memStr (a, ss))) args
    in List.all (fn a => memStr (a, attacked)) outside end

  (* ------------------------------------------------------------------ grounded: least fixpoint of F from {} *)

  fun groundedFix (af : af) =
    let
      fun iter s =
        let val s' = characteristic af s
        in if setEq (s, s') then s else iter s' end
    in iter [] end

  (* ------------------------------------------------------------------ subset enumeration (fixed order) *)

  (* all subsets of a sorted list, each subset returned sorted *)
  fun powerset [] = [[]]
    | powerset (x::xs) =
        let val rest = powerset xs
        in rest @ List.map (fn s => x :: s) rest end

  (* keep the subset-maximal members of a set of extensions *)
  fun maximal xss =
    List.filter
      (fn s => not (List.exists
                      (fn t => not (setEq (s, t)) andalso subset (s, t)) xss))
      xss

  (* the unique least complete extension: the complete extension that is a
     subset of every complete extension. *)
  fun leastComplete completes =
    case List.find (fn s => List.all (fn t => subset (s, t)) completes) completes of
        SOME s => s
      | NONE   => (* should not happen for Dung AFs *) []

  (* ================================================================== engine A: labelling / fixpoint *)
  structure Label =
  struct
    fun grounded af = normStrs (groundedFix (norm af))

    fun complete af0 =
      let val af as {args, ...} = norm af0
      in normSet (List.filter (fn s => isComplete af s) (powerset args)) end

    fun preferred af = normSet (maximal (complete af))

    fun stable af0 =
      let val af as {args, ...} = norm af0
      in normSet (List.filter (fn s => isStable af s) (powerset args)) end
  end

  (* ================================================================== engine B: SAT encoding *)
  structure Sat =
  struct
    (* Arguments are indexed 1..n in canonical (sorted) order; variable i means
       "argument i is In".  `attackers i` lists the indices attacking i. *)
    fun index ({args, attacks} : af) =
      let
        val n = List.length args
        val tagged = ListPair.zip (args, List.tabulate (n, fn i => i + 1))
        fun idxOf a =
          case List.find (fn (x,_) => x = a) tagged of
              SOME (_, i) => i
            | NONE        => raise Arg a
        val pairs = List.map (fn (a,b) => (idxOf a, idxOf b)) attacks
        val table =
          Vector.tabulate (n, fn k =>
            List.mapPartial (fn (a,b) => if b = k + 1 then SOME a else NONE) pairs)
      in
        { n = n, pairs = pairs
        , attackers = fn i => Vector.sub (table, i - 1)
        , indices = List.tabulate (n, fn i => i + 1) }
      end

    (* for each attack (a,b) the clause (~a | ~b); a self-attack is just ~a *)
    fun conflictFreeCnf pairs : DpllSat.cnf =
      List.map (fn (a,b) => if a = b then [~a] else [~a, ~b]) pairs

    (* Complete: S is conflict-free and contains exactly the arguments it
       defends.  Auxiliary variable d(b) = n + b means "b is attacked by S":
           d(b) <-> OR of the attackers of b
           a    <-> AND of d(b) over the attackers b of a *)
    fun completeCnf af =
      let
        val { n, pairs, attackers, indices } = index af
        fun d b = n + b
        fun clauses a =
          let val bs = attackers a
          in
            (~(d a) :: bs)
            :: List.map (fn b => [~b, d a]) bs
            @ (a :: List.map (fn b => ~(d b)) bs)
              :: List.map (fn b => [~a, d b]) bs
          end
      in conflictFreeCnf pairs @ List.concat (List.map clauses indices) end

    (* Stable: S is conflict-free and every argument is in S or attacked by it *)
    fun stableCnf af =
      let val { pairs, attackers, indices, ... } = index af
      in conflictFreeCnf pairs @ List.map (fn a => a :: attackers a) indices end

    (* Enumerate the models of `cnf`, each decoded to its set of In arguments.
       Every argument variable occurs in both encodings, and models are blocked
       on the argument variables only, so each set is found exactly once. *)
    fun models (args, cnf) =
      let
        val n = List.length args
        val nameOf =
          let val arr = Vector.fromList args
          in fn i => Vector.sub (arr, i - 1) end

        (* read a (possibly partial) model as a full assignment over 1..n;
           absent => free => true *)
        fun valOf model i =
          case List.find (fn (v,_) => v = i) model of
              SOME (_, b) => b
            | NONE        => true

        (* In-set decoded from a model *)
        fun decode model =
          normStrs (List.mapPartial
            (fn i => if valOf model i then SOME (nameOf i) else NONE)
            (List.tabulate (n, fn i => i + 1)))

        (* blocking clause negating the full 1..n assignment *)
        fun block model =
          List.map (fn i => if valOf model i then ~i else i)
                   (List.tabulate (n, fn i => i + 1))

        fun loop (cnf, acc) =
          case DpllSat.solve cnf of
              NONE => acc
            | SOME model =>
                let val ext = decode model
                in
                  if n = 0
                  then ext :: acc   (* sole empty model; block would be [] (UNSAT next) *)
                  else loop (block model :: cnf, ext :: acc)
                end
      in
        normSet (loop (cnf, []))
      end

    fun complete af0 =
      let val af = norm af0 in models (#args af, completeCnf af) end

    fun grounded af = normStrs (leastComplete (complete af))

    fun preferred af = normSet (maximal (complete af))

    fun stable af0 =
      let val af = norm af0 in models (#args af, stableCnf af) end
  end

  (* ================================================================== combined / cross-checked *)

  fun semName Grounded  = "grounded"
    | semName Complete  = "complete"
    | semName Preferred = "preferred"
    | semName Stable    = "stable"

  fun labelOf Grounded  af = normSet [Label.grounded af]
    | labelOf Complete  af = Label.complete af
    | labelOf Preferred af = Label.preferred af
    | labelOf Stable    af = Label.stable af

  fun satOf Grounded  af = normSet [Sat.grounded af]
    | satOf Complete  af = Sat.complete af
    | satOf Preferred af = Sat.preferred af
    | satOf Stable    af = Sat.stable af

  fun extensions sem af =
    let
      val a = labelOf sem af
      val b = satOf sem af
    in
      if a = b then a
      else raise Disagree
        ("engines disagree on " ^ semName sem ^ " extensions")
    end

  fun grounded af =
    let
      val g1 = Label.grounded af
      val g2 = Sat.grounded af
    in
      if g1 = g2 then g1
      else raise Disagree "engines disagree on grounded extension"
    end

  fun credulous sem af0 a =
    let val af = norm af0
        val () = checkArg af a
        val exts = extensions sem af
    in List.exists (fn s => memStr (a, s)) exts end

  fun skeptical sem af0 a =
    let val af = norm af0
        val () = checkArg af a
        val exts = extensions sem af
    in List.all (fn s => memStr (a, s)) exts end

  (* ------------------------------------------------------------------ exported predicates: normalise first *)

  val attackedBy     = fn af => attackedBy (norm af)
  val attackersOf    = fn af => attackersOf (norm af)
  val conflictFree   = fn af => conflictFree (norm af)
  val characteristic = fn af => characteristic (norm af)
  val admissible     = fn af => admissible (norm af)
  val defends        = fn af0 => fn s => fn a =>
    let val af = norm af0
    in checkArg af a; defends af s a end
end
