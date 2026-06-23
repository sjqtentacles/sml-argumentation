(* argumentation.sml

   Dung abstract argumentation frameworks with two independent engines:

     - structure Label : a direct labelling / fixpoint engine.  The grounded
       extension is the least fixpoint of the characteristic function; the
       other semantics enumerate subsets of the (small) argument set and keep
       those satisfying the relevant predicate.

     - structure Sat : a SAT-encoding engine.  Conflict-freeness is encoded as
       CNF and every conflict-free set is enumerated with a blocking-clause
       loop over the vendored sml-sat DPLL solver; the resulting sets are then
       filtered by the same Dung predicates.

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
    fun grounded af = normStrs (groundedFix af)

    fun complete (af as {args, ...} : af) =
      normSet (List.filter (fn s => isComplete af s) (powerset args))

    fun preferred af = normSet (maximal (complete af))

    fun stable (af as {args, ...} : af) =
      normSet (List.filter (fn s => isStable af s) (powerset args))
  end

  (* ================================================================== engine B: SAT encoding *)
  structure Sat =
  struct
    (* Enumerate every conflict-free set via the vendored DPLL solver.

       Arguments are indexed 1..n in canonical (sorted) order.  Conflict-
       freeness is the CNF:  for each attack (a,b) with a<>b a clause
       (~a | ~b); a self-attack (a,a) the unit clause (~a).  All models are
       enumerated with a blocking-clause loop; each model is decoded to the
       set of In arguments.

       The solver reports a complete model over 1..numVars and leaves any
       never-occurring variable free (reported true).  A never-occurring
       index is an isolated, unattacked argument, which is In in every
       complete / preferred / grounded / stable extension, so forcing it In
       here is sound for all the semantics we then filter for. *)
    fun conflictFreeSets (af as {args, attacks} : af) =
      let
        val n = List.length args
        val idxOf =
          let val tagged = ListPair.zip (args, List.tabulate (n, fn i => i + 1))
          in fn a => case List.find (fn (x,_) => x = a) tagged of
                         SOME (_, i) => i | NONE => 0
          end
        val nameOf =
          let val arr = Vector.fromList args
          in fn i => Vector.sub (arr, i - 1) end

        val baseCnf : DpllSat.cnf =
          List.mapPartial
            (fn (a,b) =>
               let val ia = idxOf a and ib = idxOf b in
                 if ia = 0 orelse ib = 0 then NONE
                 else if ia = ib then SOME [~ia]            (* self-attack *)
                 else SOME [~ia, ~ib]                       (* (a,b): ~a | ~b *)
               end)
            attacks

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
        normSet (loop (baseCnf, []))
      end

    fun completes af =
      normSet (List.filter (fn s => isComplete af s) (conflictFreeSets af))

    fun grounded af = normStrs (leastComplete (completes af))

    fun complete af = completes af

    fun preferred af = normSet (maximal (completes af))

    fun stable af =
      normSet (List.filter (fn s => isStable af s) (conflictFreeSets af))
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

  fun credulous sem af a =
    let val exts = extensions sem af
    in List.exists (fn s => memStr (a, s)) exts end

  fun skeptical sem af a =
    let val exts = extensions sem af
    in List.all (fn s => memStr (a, s)) exts end
end
