(* sat.sig

   A small DPLL SAT solver with a DIMACS CNF parser, in pure Standard ML.

   A formula in conjunctive normal form (CNF) is represented as an
   `int list list`: an outer list of clauses, each an inner list of literals.
   A literal is a non-zero int whose magnitude names a variable (1..n) and
   whose sign gives polarity: positive means the variable, negative means its
   negation. `0` never appears in a literal (it terminates clauses in DIMACS).

   An `assignment` maps variable indices to booleans as `(int * bool) list`.
   `solve` returns a *complete* assignment over variables 1..numVars (any
   variable the search left free is reported as `true`), so a returned model
   can be fed straight back into `verify`.

   No FFI, threads, clock or randomness: the same inputs always produce the
   same outputs under MLton and Poly/ML. The search is deterministic. *)

signature SAT =
sig
  type cnf = int list list
  type assignment = (int * bool) list

  exception Dimacs of string

  (* the largest |literal| (0 if none).  This is the variable COUNT only when
     the variables are numbered 1..n without gaps: `numVars [[5]]` is 5. *)
  val numVars : cnf -> int

  (* DPLL with unit propagation and pure-literal elimination.
     SOME model if satisfiable (model complete over 1..numVars), else NONE. *)
  val solve : cnf -> assignment option

  (* satisfiability without materialising a model. *)
  val isSat : cnf -> bool

  (* does the assignment satisfy every clause?  A literal whose variable is
     unassigned counts as false, so a partial assignment must still cover
     each clause with an assigned, true literal. *)
  val verify : cnf -> assignment -> bool

  (* Parse DIMACS CNF text.  `c ...` comment lines and the `p cnf V C` header
     are ignored; clauses are whitespace-separated literals terminated by 0 and
     may span lines; an optional trailing `%` stops parsing.  Raises `Dimacs`
     on a token that is not an optional `-` followed by decimal digits, or a
     literal outside -(2^31-1) .. 2^31-1, the range where both the literal and
     its variable fit a 32-bit `int` (so parsing behaves identically under MLton
     and Poly/ML, never raising `Overflow`).  `~` is also read as a minus sign,
     because earlier versions of `toDimacs` wrote it. *)
  val parseDimacs : string -> cnf

  (* Render a CNF back to DIMACS text (with a `p cnf V C` header). *)
  val toDimacs : cnf -> string

  (* ================================================================== *)
  (* Everything below was added later.  The six functions above keep    *)
  (* their original code and behaviour, and call none of the additions. *)
  (* ================================================================== *)

  (* Raised by the functions below (never by the six above) on a formula,
     assumption, variable list or bound that is not well formed: a literal
     0, a literal equal to `Int.minInt` (its variable is not an `int`), a
     variable number <= 0 where a variable is expected, or an inconsistent
     bound.  The message says which. *)
  exception Malformed of string

  (* no literal is 0 or `Int.minInt`.  The six original functions do not
     check this: `solve [[0]]` returns `SOME []`, which `verify` rejects. *)
  val wellFormed : cnf -> bool

  (* the distinct variables of a formula in ascending order.
     Raises `Malformed` if the formula is not well formed. *)
  val variables : cnf -> int list

  (* `verify` for large inputs: the same answer as `verify cnf a` (an
     unassigned literal counts as false; if a variable is listed twice the
     first entry is the one read), in time O((|cnf| + |a|) log |a|) where
     `verify` scans the assignment list once per literal.  Raises
     `Malformed` on a literal `Int.minInt`, where `verify` overflows. *)
  val satisfies : cnf -> assignment -> bool

  (* ---------------- array engine: solveWith / solveN ----------------

     An iterative DPLL over arrays: variables are renumbered densely (so
     sparse numbering such as [[2147483647]] costs nothing), the assignment
     is an array, a trail records decision levels, unit propagation uses
     two watched literals per clause, and backtracking is chronological.
     There is still no clause learning.  Duplicate literals inside a clause
     are merged and tautological clauses dropped while loading.

     Branching rules.  `FirstUnassigned` takes the lowest-numbered
     unassigned variable, true first.  `JeroslowWang` is the two-sided rule
     of Jeroslow and Wang (1990) in its static form: each literal scores
     the sum of 2^-|c| over the input clauses c containing it, variables
     are tried in decreasing order of the two scores' sum (ties: lower
     number first) and the higher-scoring polarity first (ties: true); the
     scores are exact integers (2^(64-|c|), and 1 for clauses longer than
     64), so both compilers order alike.  `DLIS` (dynamic largest individual
     sum) picks the literal occurring in the most clauses not yet satisfied;
     `MOMS` picks the variable occurring most often in the shortest
     not-yet-satisfied clauses (ties: the larger of the smaller polarity
     count), most frequent polarity first.  DLIS and MOMS re-read the whole
     formula at every decision, by definition, so a run with d decisions
     costs d passes over it; FirstUnassigned and JeroslowWang pick a branch
     without reading the formula. *)
  datatype heuristic = FirstUnassigned | DLIS | MOMS | JeroslowWang

  datatype result = SAT of assignment | UNSAT | UNKNOWN

  (* `solveWith {assumptions, maxDecisions, heuristic} cnf`.

     assumptions   literals taken as true for this call only.  They are
                   decided first, in the order given, and never flipped:
                   `UNSAT` then means "unsatisfiable under the assumptions".
     maxDecisions  `SOME k`: give up with `UNKNOWN` when a (k+1)-th
                   branching decision would be needed (k < 0 counts as 0).
                   `NONE`: no limit.
     result        `SAT m`: m lists exactly the variables occurring in the
                   formula or the assumptions, in ascending order, and
                   `verify cnf m` (and `satisfies cnf m`) holds.
                   (Unlike `solve` it does not pad the model to
                   1..numVars; use `solveN` for that.)
     statistics    decisions: branching literals chosen by the heuristic
                   (assumptions and the flip of a failed branch are not
                   counted); propagations: literals assigned by unit
                   propagation, the formula's own unit clauses included;
                   conflicts: times a clause was found falsified.
                   Each counter stops at 2^31-1, so a long run never
                   raises `Overflow` and both compilers report the same.
                   A maxDecisions above 2^31-1 is read as 2^31-1.

     A variable that occurs in one polarity only (assumptions count as
     occurrences, literals of the dropped tautological clauses do not) is
     set to that polarity before the search starts.
     Raises `Malformed` on a literal 0 or `Int.minInt` in the formula or
     the assumptions. *)
  val solveWith :
    {assumptions : int list, maxDecisions : int option, heuristic : heuristic}
    -> cnf
    -> result * {decisions : int, propagations : int, conflicts : int}

  (* `solveFrom counts` is `solveWith` with the three counters starting at
     `counts` instead of 0.  Passing one call's statistics to the next adds
     up the work of a series of calls, and maxDecisions, which is compared
     with the running total, then limits the series as a whole.  Starting
     values above 2^31-1 are read as 2^31-1.  Raises `Malformed` like
     `solveWith`, and on a negative starting value. *)
  val solveFrom :
    {decisions : int, propagations : int, conflicts : int}
    -> {assumptions : int list, maxDecisions : int option, heuristic : heuristic}
    -> cnf
    -> result * {decisions : int, propagations : int, conflicts : int}

  (* `solveN n cnf`: the array engine (JeroslowWang, no assumptions, no
     limit) with `solve`'s model shape: `SOME m` with m complete over 1..n,
     variables that do not occur reported as `true`.  `solveN (numVars cnf)
     cnf` is therefore a faster stand-in for `solve cnf`, though it may
     return a different model.  Raises `Malformed` if n < 0, if a variable
     exceeds n, or if the formula is not well formed.  The model has n
     entries, so a huge n exhausts memory exactly as `solve` does. *)
  val solveN : int -> cnf -> assignment option

  (* ---------------- model enumeration ----------------

     All four functions work over the variables that OCCUR in the formula
     (`variables cnf`), not 1..numVars: a model assigns each of them, and
     two models differ on at least one.  They walk the DPLL tree once and
     backtrack after each model, so no blocking clauses are added and the
     cost is the size of the tree, which is exponential in general (there
     is no component caching).  Order is deterministic and the same under
     both compilers.  All raise `Malformed` like `solveWith`.

     foldModels f z cnf   folds f over every model, in the order found.
     allModels cnf        the models as a list; length = countModels cnf.
     countModels cnf      their number, without listing them: a branch on
                          which every clause is already satisfied adds 2^k
                          for its k unassigned variables at once.
     projectedModels vs cnf
                          the distinct assignments to the variables vs that
                          extend to a model.  Each lists vs in the order
                          given (repeats dropped); a variable of vs that
                          does not occur in the formula is free and takes
                          both values.  Raises `Malformed` on a variable
                          number <= 0. *)
  val foldModels      : (assignment * 'a -> 'a) -> 'a -> cnf -> 'a
  val allModels       : cnf -> assignment list
  val countModels     : cnf -> IntInf.int
  val projectedModels : int list -> cnf -> assignment list

  (* ---------------- DIMACS, strictly ----------------

     `parseDimacsStrict` reads the same format as `parseDimacs` but checks
     it.  It raises `Dimacs "line N: ..."` (N counts from 1) when
       - the `p cnf V C` line is missing, repeated, or not exactly those
         four fields with V and C in 0 .. 2^31-1;
       - a clause literal appears before the `p` line;
       - a token is not an optional `-` followed by decimal digits (so `~2`,
         `+2` and `-0` are rejected), or lies outside -(2^31-1) .. 2^31-1;
       - a literal's variable exceeds V;
       - the last clause is not terminated by 0;
       - the number of clauses differs from C.
     Lines whose first non-blank character is `c` are comments, anywhere.
     A line whose first token is `%` ends the input (the rest is ignored),
     as in the SATLIB benchmark files.  CR LF line ends are accepted. *)
  val parseDimacsStrict :
    string -> {numVars : int, numClauses : int, clauses : cnf}

  (* `toDimacs` with a stated variable count, so that declared but unused
     variables survive a round trip through `parseDimacsStrict`.  Raises
     `Malformed` if numVars < 0 or a literal is 0, `Int.minInt`, or names a
     variable above numVars. *)
  val toDimacsWith : {numVars : int} -> cnf -> string

  (* (v, true) -> v, (v, false) -> ~v, and back.  `toLits` raises
     `Malformed` on a variable <= 0, `fromLits` on a literal 0 or
     `Int.minInt`. *)
  val toLits   : assignment -> int list
  val fromLits : int list -> assignment

  (* Solver output in the SAT Competition text form: `NONE` gives
     "s UNSATISFIABLE\n"; `SOME m` gives "s SATISFIABLE\n" followed by
     `v` lines (at most 78 characters each) listing `toLits m` and a final
     0.  Raises `Malformed` as `toLits` does. *)
  val showResult : assignment option -> string

  (* Reads that form back.  `c` lines and blank lines are skipped; exactly
     one `s` line is required; `v` lines may come before or after it.
     Raises `Dimacs "line N: ..."` on any other line, on a status other
     than SATISFIABLE / UNSATISFIABLE (so on `s UNKNOWN`), on a malformed
     or out-of-range literal, on values that do not end with 0 or continue
     after it, on a variable listed twice, and on values given with
     UNSATISFIABLE.  (An error found only at the end of the text, here and
     in `parseDimacsStrict`, is reported at the last non-blank line.)
     A SATISFIABLE answer without `v` lines gives `SOME []`.  Variables
     come back in the order written. *)
  val parseResult : string -> assignment option

  (* ---------------- Tseitin encoding ----------------

     Turns a propositional formula into an equisatisfiable CNF whose size
     is linear in the formula's, by naming each connective with a fresh
     variable (Tseitin 1968).  `encodePG` / `assertFmPG` emit only the
     half of each definition that the connective's polarity needs
     (Plaisted and Greenbaum 1986).

     `next` is the first unused variable number: every `Var` in the
     formula must be >= 1 and < next, fresh variables are numbered from
     next upwards, and the returned `next` is the first one still unused.
     Raises `Malformed` if next < 1, a `Var` is out of that range, or a
     fresh variable would need the number 2^31-1 or more (the largest
     fresh variable is 2^31-2, so that the returned `next` is an int).

     encode    clauses that define `root` (a literal, possibly negative and
               possibly an input variable) as equivalent to the formula.
               Add the unit clause [root] to assert it, [~root] to deny it.
               Every assignment of the inputs extends to exactly one model
               of `clauses`.
     encodePG  the same shape, but `clauses` only guarantee root -> formula:
               use it to ASSERT root.  Fewer clauses; models restricted to
               the inputs are still exactly the formula's models, but one
               input assignment may extend in several ways.
     assertFm  clauses satisfiable exactly by the formula's models (on the
               inputs), each extending in exactly one way.  A top-level
               `And` is split into its conjuncts and a top-level `Or` /
               `Imp` becomes one clause over its parts.
     assertFmPG  as assertFm with polarity-reduced definitions.

     `And []` is true and `Or []` is false.  No function recurses on the
     formula's depth; nesting of any depth is fine. *)
  structure Tseitin :
  sig
    datatype fm =
        Var of int
      | Not of fm
      | And of fm list
      | Or  of fm list
      | Imp of fm * fm
      | Iff of fm * fm
      | Xor of fm * fm

    (* truth value under an environment for the variables *)
    val eval   : (int -> bool) -> fm -> bool
    (* largest variable number in the formula (0 if it has none) *)
    val maxVar : fm -> int

    val encode     : {next : int} -> fm -> {clauses : cnf, root : int, next : int}
    val encodePG   : {next : int} -> fm -> {clauses : cnf, root : int, next : int}
    val assertFm   : {next : int} -> fm -> {clauses : cnf, next : int}
    val assertFmPG : {next : int} -> fm -> {clauses : cnf, next : int}
  end

  (* ---------------- cardinality constraints ----------------

     Each function takes `{next}` (the first unused variable number, as in
     `Tseitin`) and a list of literals, and returns clauses that hold
     exactly when the stated number of those literals is true, plus the
     new `next`.  The list is a multiset: a literal listed twice counts
     twice.  Raises `Malformed` if next < 1, a literal is 0 or
     `Int.minInt`, a literal's variable is >= next, or a new variable would
     need the number 2^31-1 or more.

     atLeastOne            one clause.
     atMostOnePairwise     n(n-1)/2 binary clauses, no new variables.
     atMostOneSequential   Sinz's sequential counter for k = 1 (the
                           "ladder"): 3n-4 clauses, n-1 new variables.
     atMostOneCommander    Klieber and Kwon's commander encoding with
                           groups of three: linear size.
     atMostOne             pairwise up to 5 literals, sequential above.
     exactlyOne            atLeastOne + atMostOne.
     atMostK / atLeastK / exactlyK k
                           Sinz (2005) sequential counter LT(n,k): about
                           2nk clauses and (n-1)k new variables.  atLeastK k
                           is atMostK (n-k) over the negated literals.
     atMostKTotalizer / atLeastKTotalizer / exactlyKTotalizer k
                           Bailleux and Boufkhad (2003) totalizer, with the
                           unary counters cut off just above k.
     totalizer             the uncut totalizer itself: `outputs` are n
                           literals, the j-th (from 1) true exactly when at
                           least j inputs are true.  O(n^2) clauses.
     xorChain b            the parity of the literals is b (true = odd):
                           a chain of n-2 new variables, 4 clauses each.

     Any k is accepted: a bound that cannot be met gives the empty clause
     `[[]]`, one that always holds gives `[]`.  The pairwise, commander,
     totalizer and xorChain encodings determine their new variables
     uniquely, so they preserve the number of models; the sequential
     counter does not (count with `projectedModels` over the inputs). *)
  structure Card :
  sig
    type enc = {next : int} -> int list -> {clauses : cnf, next : int}
    val atLeastOne          : enc
    val atMostOne           : enc
    val atMostOnePairwise   : enc
    val atMostOneSequential : enc
    val atMostOneCommander  : enc
    val exactlyOne          : enc
    val atMostK             : int -> enc
    val atLeastK            : int -> enc
    val exactlyK            : int -> enc
    val atMostKTotalizer    : int -> enc
    val atLeastKTotalizer   : int -> enc
    val exactlyKTotalizer   : int -> enc
    val totalizer :
      {next : int} -> int list -> {clauses : cnf, outputs : int list, next : int}
    val xorChain            : bool -> enc
  end
end
