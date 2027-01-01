(* sat.sml - DPLL SAT solver + DIMACS parser.

   Scope: classic DPLL (Davis-Putnam-Logemann-Loveland) with unit propagation
   and pure-literal elimination, plus chronological backtracking via a binary
   branch on the first unassigned literal.  No clause learning / CDCL: DPLL is
   complete and sufficient for the small instances exercised here.  The state
   is a purely functional assignment (an int->bool assoc list); clauses are
   re-simplified against it at each node, which keeps the code obviously
   correct at the cost of speed (fine for these sizes). *)

structure Sat :> SAT =
struct
  type cnf = int list list
  type assignment = (int * bool) list

  exception Dimacs of string

  fun lookup (_ : int) [] = NONE
    | lookup v ((k, b) :: rest) = if k = v then SOME b else lookup v rest

  fun numVars cnf =
    List.foldl
      (fn (cl, m) => List.foldl (fn (l, m) => Int.max (m, abs l)) m cl)
      0 cnf

  (* ---------------------------------------------------------------- *)
  (* DPLL search.  Returns SOME partial-assignment if satisfiable.    *)

  datatype simp = Sat | Keep of int list

  fun dpllSearch clauses =
    let
      fun litTrue assign l =
        case lookup (abs l) assign of SOME b => (l > 0) = b | NONE => false
      fun litFalse assign l =
        case lookup (abs l) assign of SOME b => (l > 0) <> b | NONE => false

      (* Simplify every clause under `assign`:
           - drop satisfied clauses,
           - drop falsified literals,
           - report a conflict (NONE) if a clause becomes empty.
         Returned clauses contain only currently-unassigned literals. *)
      fun simplify assign =
        let
          fun simpC c =
            if List.exists (litTrue assign) c then Sat
            else Keep (List.filter (fn l => not (litFalse assign l)) c)
          fun go [] acc = SOME (List.rev acc)
            | go (c :: cs) acc =
                case simpC c of
                  Sat => go cs acc
                | Keep [] => NONE
                | Keep ls => go cs (ls :: acc)
        in go clauses [] end

      fun findUnit cs =
        case List.find (fn c => case c of [_] => true | _ => false) cs of
          SOME [l] => SOME l
        | _ => NONE

      (* a literal is pure if its negation never occurs in the remaining set. *)
      fun findPure cs =
        let val lits = List.concat cs
        in List.find (fn l => not (List.exists (fn m => m = ~l) lits)) lits end

      fun dpll assign =
        case simplify assign of
          NONE => NONE
        | SOME [] => SOME assign
        | SOME cs =>
            (case findUnit cs of
               SOME l => dpll ((abs l, l > 0) :: assign)
             | NONE =>
                 case findPure cs of
                   SOME l => dpll ((abs l, l > 0) :: assign)
                 | NONE =>
                     let val v = abs (List.hd (List.hd cs))
                     in case dpll ((v, true) :: assign) of
                          SOME a => SOME a
                        | NONE => dpll ((v, false) :: assign)
                     end)
    in dpll [] end

  fun isSat cnf = Option.isSome (dpllSearch cnf)

  fun solve cnf =
    case dpllSearch cnf of
      NONE => NONE
    | SOME assign =>
        let
          val n = numVars cnf
          val full =
            List.tabulate (n, fn i =>
              let val v = i + 1
              in (v, case lookup v assign of SOME b => b | NONE => true) end)
        in SOME full end

  fun verify cnf assign =
    let
      fun litTrue l =
        case lookup (abs l) assign of SOME b => (l > 0) = b | NONE => false
    in List.all (fn c => List.exists litTrue c) cnf end

  (* ---------------------------------------------------------------- *)
  (* DIMACS                                                            *)

  fun isWS c = c = #" " orelse c = #"\t" orelse c = #"\r" orelse c = #"\n"

  fun parseDimacs text =
    let
      val lines = String.fields (fn c => c = #"\n") text
      fun firstNonWS line =
        List.find (fn c => not (isWS c)) (String.explode line)
      fun dataToks line =
        case firstNonWS line of
          NONE => []                       (* blank line *)
        | SOME #"c" => []                  (* comment *)
        | SOME #"p" => []                  (* header *)
        | _ => String.tokens isWS line
      val toks = List.concat (List.map dataToks lines)
      fun untilPct [] = []
        | untilPct (t :: ts) = if t = "%" then [] else t :: untilPct ts
      (* Parse via `IntInf` and bounds-check into the fixed 32-bit range.
         `Int.fromString` raises `Overflow` past 2^31 on MLton (32-bit int)
         but not on Poly/ML (63-bit int); routing through `IntInf` and
         rejecting out-of-range values keeps the parser total and identical
         on both compilers.  -2^31 is rejected too: its variable, 2^31, is not
         a 32-bit `int`, so `abs` of it would overflow on MLton.
         `IntInf.fromString` stops at the first non-digit and also accepts `+`,
         so the token's shape is checked first. A `~` sign is let through:
         earlier versions of `toDimacs` wrote it. *)
      fun isIntTok t =
        let
          val digits =
            if String.isPrefix "-" t orelse String.isPrefix "~" t
            then String.extract (t, 1, NONE) else t
        in digits <> "" andalso List.all Char.isDigit (String.explode digits) end
      fun parseInt t =
        case (if isIntTok t then IntInf.fromString t else NONE) of
          SOME n =>
            if n >= ~2147483647 andalso n <= 2147483647
            then IntInf.toInt n
            else raise Dimacs ("integer literal out of range: " ^ t)
        | NONE => raise Dimacs ("not an integer literal: " ^ t)
      val ints = List.map parseInt (untilPct toks)
      fun build [] cur acc =
            if List.null cur then List.rev acc
            else List.rev (List.rev cur :: acc)
        | build (0 :: rest) cur acc = build rest [] (List.rev cur :: acc)
        | build (x :: rest) cur acc = build rest (x :: cur) acc
    in build ints [] [] end

  fun toDimacs cnf =
    let
      (* DIMACS writes negatives with `-`; `Int.toString` uses SML's `~`. *)
      fun litStr l =
        String.map (fn c => if c = #"~" then #"-" else c) (Int.toString l)
      val n = numVars cnf
      val c = List.length cnf
      val header = "p cnf " ^ Int.toString n ^ " " ^ Int.toString c ^ "\n"
      val body =
        String.concat
          (List.map
             (fn cl =>
                String.concatWith " " (List.map litStr cl) ^ " 0\n")
             cnf)
    in header ^ body end

  (* ================================================================== *)
  (* Later additions.  Nothing above this line was changed, and nothing *)
  (* below is called by it.                                             *)
  (* ================================================================== *)

  exception Malformed of string

  datatype heuristic = FirstUnassigned | DLIS | MOMS | JeroslowWang
  datatype result = SAT of assignment | UNSAT | UNKNOWN

  (* Largest variable number the encoders will create, fixed at 2^31-1 so
     that MLton (32-bit int) and Poly/ML (63-bit int) agree. *)
  val maxVarNo = 2147483647

  fun isMinInt l = case Int.minInt of SOME m => l = m | NONE => false
  fun badLit l = l = 0 orelse isMinInt l

  fun wellFormed cnf = List.all (fn c => not (List.exists badLit c)) cnf

  (* tail-recursive map: clause lists can be long *)
  fun mapT f xs = List.rev (List.foldl (fn (x, acc) => f x :: acc) [] xs)

  fun checkLit what l =
    if l = 0 then raise Malformed (what ^ ": literal 0")
    else if isMinInt l then raise Malformed (what ^ ": literal Int.minInt")
    else ()

  (* In-place heap sort, ascending under `lt`.  Not stable; every caller
     sorts under a total order, so the result is unique. *)
  fun heapSort (lt : 'a * 'a -> bool) (a : 'a array) =
    let
      val n = Array.length a
      fun swap (i, j) =
        let val t = Array.sub (a, i)
        in Array.update (a, i, Array.sub (a, j)); Array.update (a, j, t) end
      fun sift (i, m) =
        let val l = 2 * i + 1
        in
          if l >= m then ()
          else
            let
              val r = l + 1
              val c = if r < m andalso lt (Array.sub (a, l), Array.sub (a, r))
                      then r else l
            in
              if lt (Array.sub (a, i), Array.sub (a, c))
              then (swap (i, c); sift (c, m)) else ()
            end
        end
      fun build i = if i < 0 then () else (sift (i, n); build (i - 1))
      fun extract m =
        if m <= 1 then () else (swap (0, m - 1); sift (0, m - 1); extract (m - 1))
    in build (n div 2 - 1); extract n end

  (* Sorted, duplicate-free table of the variables of `cnf` and of the
     literals/variables in `extra`.  Returns the array and the count of
     valid entries at its front.  The caller has validated the literals. *)
  fun varTable (cnf : cnf, extra : int list) =
    let
      val total =
        List.foldl (fn (c, n) => n + List.length c) (List.length extra) cnf
      val vars = Array.array (total, 0)
      val k = ref 0
      fun put l = (Array.update (vars, !k, abs l); k := !k + 1)
      val () = List.app (List.app put) cnf
      val () = List.app put extra
      val () = heapSort (op <) vars
      fun dd (i, j) =
        if i >= total then j
        else if j > 0 andalso Array.sub (vars, j - 1) = Array.sub (vars, i)
        then dd (i + 1, j)
        else (Array.update (vars, j, Array.sub (vars, i)); dd (i + 1, j + 1))
    in (vars, dd (0, 0)) end

  fun variables cnf =
    let
      val () = List.app (List.app (checkLit "variables")) cnf
      val (vars, nv) = varTable (cnf, [])
      fun go (i, acc) = if i < 0 then acc else go (i - 1, Array.sub (vars, i) :: acc)
    in go (nv - 1, []) end

  (* `verify` in O((|cnf| + |assignment|) log |assignment|): sort the
     assignment by variable, keeping the position so that the first entry
     for a repeated variable wins as it does in `verify`, then look each
     literal up by binary search. *)
  fun satisfies (cnf : cnf) (assign : assignment) =
    let
      val () =
        List.app
          (List.app
             (fn l => if isMinInt l
                      then raise Malformed "satisfies: literal Int.minInt"
                      else ()))
          cnf
      val a =
        Array.fromList
          (#2 (List.foldl (fn ((v, b), (i, acc)) => (i + 1, (v, i, b) :: acc))
                          (0, []) assign))
      val () =
        heapSort (fn ((v, i, _), (w, j, _)) => v < w orelse (v = w andalso i < j)) a
      val n = Array.length a
      (* leftmost entry with key >= v *)
      fun lower (v, lo, hi) =
        if lo >= hi then lo
        else
          let val mid = lo + (hi - lo) div 2
          in if #1 (Array.sub (a, mid)) < v then lower (v, mid + 1, hi)
             else lower (v, lo, mid)
          end
      fun litTrue l =
        let val v = abs l
            val i = lower (v, 0, n)
        in
          i < n
          andalso (case Array.sub (a, i) of (w, _, b) => w = v andalso (l > 0) = b)
        end
    in List.all (fn c => List.exists litTrue c) cnf end

  (* ---------------------------------------------------------------- *)
  (* Array engine.

     Literal codes: variable index i (0-based position in the sorted
     variable table) gives code 2i for the positive literal and 2i+1 for
     the negative one.  `lv` holds, per code, 0 = unassigned, 1 = true,
     2 = false.  Clauses live end to end in `lits`; clause c occupies
     cstart[c] .. cstart[c+1]-1 and its two watched literals are kept in
     the first two places (Moskewicz et al., "Chaff: Engineering an
     Efficient SAT Solver", DAC 2001, for the watching scheme).

     One search routine serves solving, enumeration, counting and
     projection: `onLeaf` is called at every leaf that is a model (or, when
     `track` is set, at every node where all clauses are satisfied) and
     says whether to go on. *)

  datatype status = Exhausted | Stopped | Budget

  type leaf =
    { nv : int,            (* number of variables *)
      vars : int array,    (* index -> original variable number *)
      lv : int array,      (* literal code -> 0 / 1 / 2 *)
      pv : int array,      (* projection variables, as indices *)
      free : int }         (* variables still unassigned *)

  type counts = {decisions : int, propagations : int, conflicts : int}
  val noCounts : counts = {decisions = 0, propagations = 0, conflicts = 0}

  (* The statistics counters stop at 2^31-1 instead of passing it: a long
     run must not raise `Overflow` where `int` has 32 bits, and must report
     the same numbers where it has more. *)
  val maxCount = 2147483647
  fun tallyBy (r, k) =      (* 0 <= k *)
    let val n = !r
    in r := (if n > maxCount - k then maxCount else n + k) end
  fun tally r = tallyBy (r, 1)

  fun search {cnf : cnf, assumptions : int list, projection : int list,
              start : counts,
              projecting : bool, maxDecisions : int option,
              heuristic : heuristic, pure : bool, track : bool,
              onLeaf : leaf -> bool} =
    let
      val () = List.app (List.app (checkLit "clause")) cnf
      val () = List.app (checkLit "assumption") assumptions
      val () =
        List.app
          (fn v => if v <= 0
                   then raise Malformed "projection: variable number <= 0"
                   else ())
          projection

      val (vars, nv) = varTable (cnf, assumptions @ projection)
      fun idx v =
        let
          fun bs (lo, hi) =
            let val mid = lo + (hi - lo) div 2
                val x = Array.sub (vars, mid)
            in if x = v then mid
               else if x < v then bs (mid + 1, hi) else bs (lo, mid)
            end
        in bs (0, nv) end
      fun code l = let val i = idx (abs l) in if l > 0 then 2 * i else 2 * i + 1 end
      fun flip x = if x mod 2 = 0 then x + 1 else x - 1

      (* ---- load clauses: merge duplicate literals, drop tautologies ---- *)
      val maxL = List.foldl (fn (c, n) => n + List.length c) 0 cnf
      val maxC = List.length cnf
      val lits = Array.array (maxL, 0)
      val cstart = Array.array (maxC + 1, 0)
      val stamp = Array.array (2 * nv, ~1)
      val nc = ref 0
      val nl = ref 0
      val tick = ref 0
      val hasEmpty = ref false
      fun addClause c =
        let
          val t = !tick
          val () = tick := t + 1
          val s = !nl
          fun go [] = true
            | go (l :: r) =
                let val x = code l
                in
                  if Array.sub (stamp, x) = t then go r
                  else if Array.sub (stamp, flip x) = t then false
                  else (Array.update (stamp, x, t);
                        Array.update (lits, !nl, x);
                        nl := !nl + 1;
                        go r)
                end
        in
          if go c then
            (if !nl = s then hasEmpty := true
             else (nc := !nc + 1; Array.update (cstart, !nc, !nl)))
          else nl := s
        end
      val () = List.app addClause cnf
      val nc = !nc

      val lv = Array.array (2 * nv, 0)
      val trail = Array.array (nv, 0)
      val ts = ref 0
      val qhead = ref 0

      (* occurrence lists and satisfied-clause counters, only when tracking *)
      val occ = Array.array (if track then 2 * nv else 0, [] : int list)
      val satCnt = Array.array (if track then nc else 0, 0)
      val numSat = ref 0
      val () =
        if track then
          let
            fun perClause c =
              if c < 0 then ()
              else
                let
                  fun perLit i =
                    if i < Array.sub (cstart, c) then ()
                    else
                      let val x = Array.sub (lits, i)
                      in Array.update (occ, x, c :: Array.sub (occ, x));
                         perLit (i - 1)
                      end
                in perLit (Array.sub (cstart, c + 1) - 1); perClause (c - 1) end
          in perClause (nc - 1) end
        else ()

      fun assign x =
        (Array.update (lv, x, 1);
         Array.update (lv, flip x, 2);
         Array.update (trail, !ts, x);
         ts := !ts + 1;
         if track then
           List.app
             (fn c =>
                let val k = Array.sub (satCnt, c)
                in Array.update (satCnt, c, k + 1);
                   if k = 0 then numSat := !numSat + 1 else ()
                end)
             (Array.sub (occ, x))
         else ())

      fun undoTo pos =
        if !ts <= pos then qhead := pos
        else
          let val x = Array.sub (trail, !ts - 1)
          in
            Array.update (lv, x, 0);
            Array.update (lv, flip x, 0);
            ts := !ts - 1;
            (if track then
               List.app
                 (fn c =>
                    let val k = Array.sub (satCnt, c)
                    in Array.update (satCnt, c, k - 1);
                       if k = 1 then numSat := !numSat - 1 else ()
                    end)
                 (Array.sub (occ, x))
             else ());
            undoTo pos
          end

      (* ---- watches ---- *)
      val watches = Array.array (2 * nv, [] : int list)
      (* Per clause, where the search for a replacement watch resumes.
         Without it a long clause whose literals are falsified one by one
         is rescanned from its start each time, quadratic in its length
         (the fix is the one described by Gent, "Optimal Implementation of
         Watched Literals and More General Techniques", JAIR 48, 2013). *)
      val cpos = Array.tabulate (nc, fn c => Array.sub (cstart, c) + 2)
      fun watch (x, c) = Array.update (watches, x, c :: Array.sub (watches, x))
      val units = ref ([] : int list)
      val () =
        let
          fun go c =
            if c < 0 then ()
            else
              let val s = Array.sub (cstart, c)
              in
                (if Array.sub (cstart, c + 1) - s = 1
                 then units := Array.sub (lits, s) :: !units
                 else (watch (Array.sub (lits, s), c);
                       watch (Array.sub (lits, s + 1), c)));
                go (c - 1)
              end
        in go (nc - 1) end

      fun counter n =
        if n < 0 then raise Malformed "solveFrom: negative count"
        else ref (Int.min (n, maxCount))
      val decisions = counter (#decisions start)
      val propagations = counter (#propagations start)
      val conflicts = counter (#conflicts start)

      (* Unit propagation over the trail from `qhead`.  true = conflict. *)
      fun run () =
        if !qhead >= !ts then false
        else
          let
            val fl = flip (Array.sub (trail, !qhead))   (* now false *)
            val () = qhead := !qhead + 1
            fun go ([], kept) = (Array.update (watches, fl, kept); false)
              | go (c :: rest, kept) =
                  let
                    val s = Array.sub (cstart, c)
                    val e = Array.sub (cstart, c + 1)
                    val () =
                      if Array.sub (lits, s) = fl
                      then (Array.update (lits, s, Array.sub (lits, s + 1));
                            Array.update (lits, s + 1, fl))
                      else ()
                    val other = Array.sub (lits, s)
                    val ov = Array.sub (lv, other)
                  in
                    if ov = 1 then go (rest, c :: kept)
                    else
                      let
                        (* look for a literal that is not false, starting
                           where the last search of this clause stopped and
                           wrapping round once *)
                        val start = Array.sub (cpos, c)
                        fun find (i, stop) =
                          if i >= stop then ~1
                          else if Array.sub (lv, Array.sub (lits, i)) <> 2 then i
                          else find (i + 1, stop)
                        val j =
                          let val j = find (start, e)
                          in if j >= 0 then j else find (s + 2, start) end
                      in
                        if j >= 0 then
                          let val y = Array.sub (lits, j)
                          in Array.update (lits, j, fl);
                             Array.update (lits, s + 1, y);
                             Array.update (cpos, c, j);
                             watch (y, c);
                             go (rest, kept)
                          end
                        else if ov = 2 then
                          (Array.update (watches, fl,
                                         List.revAppend (kept, c :: rest));
                           true)
                        else
                          (assign other; go (rest, c :: kept))
                      end
                  end
          in
            if go (Array.sub (watches, fl), []) then true else run ()
          end

      (* Everything `run` adds to the trail is a propagation, so they are
         counted once per call and the inner loop keeps no counter. *)
      fun propagate () =
        let
          val from = !ts
          val conflict = run ()
        in tallyBy (propagations, !ts - from); conflict end

      (* ---- decision levels ---- *)
      val level = ref 0
      val lstart = Array.array (nv + 1, 0)
      val flipped = Array.array (nv + 1, false)
      val isProj = Array.array (nv + 1, false)
      val scanFrom = Array.array (nv + 1, 0)   (* cursor into `order` *)
      val pscan = Array.array (nv + 1, 0)      (* cursor into `pv` *)

      fun newLevel (x, fl, pr, sf, ps) =
        let val l = !level + 1
        in
          level := l;
          Array.update (lstart, l, !ts);
          Array.update (flipped, l, fl);
          Array.update (isProj, l, pr);
          Array.update (scanFrom, l, sf);
          Array.update (pscan, l, ps);
          assign x
        end

      (* Undo to the most recent decision not yet flipped and flip it.
         false = none left. *)
      fun backtrack () =
        let val l = !level
        in
          if l = 0 then false
          else
            let
              val p = Array.sub (lstart, l)
              val x = Array.sub (trail, p)
            in
              undoTo p;
              if Array.sub (flipped, l) then (level := l - 1; backtrack ())
              else (Array.update (flipped, l, true); assign (flip x); true)
            end
        end

      fun popNonProj () =
        let val l = !level
        in
          if l > 0 andalso not (Array.sub (isProj, l))
          then (undoTo (Array.sub (lstart, l)); level := l - 1; popNonProj ())
          else ()
        end

      (* ---- projection variables, in the order given, repeats dropped ---- *)
      val pv =
        let
          val seen = Array.array (nv, false)
          val xs =
            List.foldl
              (fn (v, acc) =>
                 let val i = idx v
                 in if Array.sub (seen, i) then acc
                    else (Array.update (seen, i, true); i :: acc)
                 end)
              [] projection
        in Array.fromList (List.rev xs) end
      val np = Array.length pv

      (* ---- static branching order (FirstUnassigned, JeroslowWang) ---- *)
      val order = Array.tabulate (nv, fn i => i)
      val phase = Array.array (nv, true)
      val () =
        case heuristic of
          JeroslowWang =>
            let
              val pw = Vector.tabulate (65, fn i => IntInf.pow (2, i))
              val score = Array.array (2 * nv, 0 : IntInf.int)
              fun perClause c =
                if c >= nc then ()
                else
                  let
                    val s = Array.sub (cstart, c)
                    val e = Array.sub (cstart, c + 1)
                    val w = Vector.sub (pw, Int.max (0, 64 - (e - s)))
                    fun perLit i =
                      if i >= e then ()
                      else
                        let val x = Array.sub (lits, i)
                        in Array.update (score, x, Array.sub (score, x) + w);
                           perLit (i + 1)
                        end
                  in perLit s; perClause (c + 1) end
              val () = perClause 0
              val both =
                Array.tabulate (nv, fn i =>
                  Array.sub (score, 2 * i) + Array.sub (score, 2 * i + 1))
              fun ahead (a, b) =
                let val sa = Array.sub (both, a) val sb = Array.sub (both, b)
                in sa > sb orelse (sa = sb andalso a < b) end
              fun setPhase i =
                if i >= nv then ()
                else (Array.update (phase, i,
                        Array.sub (score, 2 * i) >= Array.sub (score, 2 * i + 1));
                      setPhase (i + 1))
            in heapSort ahead order; setPhase 0 end
        | _ => ()

      (* ---- dynamic branching (DLIS, MOMS): one pass over the formula ---- *)
      val cnt =
        Array.array
          (case heuristic of DLIS => 2 * nv | MOMS => 2 * nv | _ => 0, 0)

      (* ~1 if clause c is satisfied, else its number of unassigned literals *)
      fun openCount c =
        let
          val e = Array.sub (cstart, c + 1)
          fun go (i, n) =
            if i >= e then n
            else
              case Array.sub (lv, Array.sub (lits, i)) of
                1 => ~1
              | 0 => go (i + 1, n + 1)
              | _ => go (i + 1, n)
        in go (Array.sub (cstart, c), 0) end

      fun bump c =
        let
          val e = Array.sub (cstart, c + 1)
          fun go i =
            if i >= e then ()
            else
              let val x = Array.sub (lits, i)
              in (if Array.sub (lv, x) = 0
                  then Array.update (cnt, x, Array.sub (cnt, x) + 1) else ());
                 go (i + 1)
              end
        in go (Array.sub (cstart, c)) end

      fun pickDLIS () =
        let
          val () = Array.modify (fn _ => 0) cnt
          fun scan c =
            if c >= nc then ()
            else ((if openCount c >= 0 then bump c else ()); scan (c + 1))
          val () = scan 0
          fun best (x, bx, bc) =
            if x >= 2 * nv then bx
            else if Array.sub (lv, x) = 0 andalso Array.sub (cnt, x) > bc
            then best (x + 1, x, Array.sub (cnt, x))
            else best (x + 1, bx, bc)
        in best (0, ~1, ~1) end

      fun pickMOMS () =
        let
          val () = Array.modify (fn _ => 0) cnt
          fun shortest (c, m) =
            if c >= nc then m
            else
              let val k = openCount c
              in shortest (c + 1, if k >= 0 andalso (m < 0 orelse k < m) then k else m)
              end
          val m = shortest (0, ~1)
          fun scan c =
            if c >= nc then ()
            else ((if openCount c = m then bump c else ()); scan (c + 1))
          val () = if m >= 0 then scan 0 else ()
          (* best variable by (sum of both counts, smaller count) *)
          fun best (i, bi, bs, bm) =
            if i >= nv then bi
            else if Array.sub (lv, 2 * i) <> 0 then best (i + 1, bi, bs, bm)
            else
              let
                val p = Array.sub (cnt, 2 * i)
                val n = Array.sub (cnt, 2 * i + 1)
                val s = p + n
                val mn = Int.min (p, n)
              in
                if s > bs orelse (s = bs andalso mn > bm)
                then best (i + 1, i, s, mn)
                else best (i + 1, bi, bs, bm)
              end
          val i = best (0, ~1, ~1, ~1)
        in
          if i < 0 then ~1
          else if Array.sub (cnt, 2 * i) >= Array.sub (cnt, 2 * i + 1)
          then 2 * i else 2 * i + 1
        end

      (* at most maxCount, so that a saturated counter still reaches it *)
      val limit =
        case maxDecisions of
          NONE => ~1
        | SOME k => if k < 0 then 0 else Int.min (k, maxCount)

      fun stats () =
        {decisions = !decisions, propagations = !propagations,
         conflicts = !conflicts}

      fun leafRec () : leaf =
        {nv = nv, vars = vars, lv = lv, pv = pv, free = nv - !ts}

      fun loop () =
        if propagate () then
          (tally conflicts;
           if backtrack () then loop () else Exhausted)
        else if !ts = nv orelse (track andalso !numSat = nc) then
          (if onLeaf (leafRec ()) then
             ((if projecting then popNonProj () else ());
              if backtrack () then loop () else Exhausted)
           else Stopped)
        else
          let
            val l = !level
            fun findP i =
              if i >= np then i
              else if Array.sub (lv, 2 * Array.sub (pv, i)) = 0 then i
              else findP (i + 1)
            val pi = findP (Array.sub (pscan, l))
          in
            if pi < np then
              (tally decisions;
               newLevel (2 * Array.sub (pv, pi), false, true,
                         Array.sub (scanFrom, l), pi);
               loop ())
            else if limit >= 0 andalso !decisions >= limit then Budget
            else
              (tally decisions;
               (case heuristic of
                  DLIS => newLevel (pickDLIS (), false, false, 0, pi)
                | MOMS => newLevel (pickMOMS (), false, false, 0, pi)
                | _ =>
                    let
                      fun findO i =
                        if Array.sub (lv, 2 * Array.sub (order, i)) = 0 then i
                        else findO (i + 1)
                      val oi = findO (Array.sub (scanFrom, l))
                      val v = Array.sub (order, oi)
                      val x = if Array.sub (phase, v) then 2 * v else 2 * v + 1
                    in newLevel (x, false, false, oi, pi) end);
               loop ())
          end

      fun assume [] = loop ()
        | assume (a :: rest) =
            let val x = code a
            in
              case Array.sub (lv, x) of
                1 => assume rest
              | 2 => Exhausted
              | _ =>
                  (newLevel (x, true, false, 0, 0);
                   if propagate ()
                   then (tally conflicts; Exhausted)
                   else assume rest)
            end

      (* root: unit clauses, then (optionally) pure literals *)
      fun rootUnits [] = true
        | rootUnits (x :: rest) =
            (case Array.sub (lv, x) of
               1 => rootUnits rest
             | 2 => false
             | _ => (assign x; tally propagations; rootUnits rest))

      fun rootPure () =
        let
          val seen = Array.array (2 * nv, false)
          fun mark i =
            if i >= !nl then ()
            else (Array.update (seen, Array.sub (lits, i), true); mark (i + 1))
          val () = mark 0
          val () = List.app (fn a => Array.update (seen, code a, true)) assumptions
          fun go i =
            if i >= nv then ()
            else
              let
                val p = Array.sub (seen, 2 * i)
                val n = Array.sub (seen, 2 * i + 1)
              in
                (if p <> n andalso Array.sub (lv, 2 * i) = 0
                 then assign (if p then 2 * i else 2 * i + 1) else ());
                go (i + 1)
              end
        in go 0 end

      val status =
        if !hasEmpty then Exhausted
        else if not (rootUnits (!units))
        then (tally conflicts; Exhausted)
        else
          ((if pure then rootPure () else ());
           if propagate () then (tally conflicts; Exhausted)
           else assume assumptions)
    in
      (status, stats ())
    end

  (* the model at a leaf where every variable is assigned *)
  fun modelOf ({nv, vars, lv, ...} : leaf) : assignment =
    let
      fun go (i, acc) =
        if i < 0 then acc
        else go (i - 1, (Array.sub (vars, i), Array.sub (lv, 2 * i) = 1) :: acc)
    in go (nv - 1, []) end

  fun solveFrom start {assumptions, maxDecisions, heuristic} cnf =
    let
      val model = ref ([] : assignment)
      val (st, stats) =
        search {cnf = cnf, assumptions = assumptions, projection = [],
                start = start,
                projecting = false, maxDecisions = maxDecisions,
                heuristic = heuristic, pure = true, track = false,
                onLeaf = fn lf => (model := modelOf lf; false)}
    in
      (case st of
         Stopped => SAT (!model)
       | Exhausted => UNSAT
       | Budget => UNKNOWN,
       stats)
    end

  fun solveWith options cnf = solveFrom noCounts options cnf

  fun solveN n cnf =
    let
      val () = if n < 0 then raise Malformed "solveN: negative variable count" else ()
      val () =
        List.app
          (List.app
             (fn l =>
                (checkLit "clause" l;
                 if abs l > n
                 then raise Malformed "solveN: variable above the stated count"
                 else ())))
          cnf
    in
      case #1 (solveWith {assumptions = [], maxDecisions = NONE,
                          heuristic = JeroslowWang} cnf) of
        SAT m =>
          let
            (* m is ascending; walk it backwards while counting n down to 1 *)
            fun go (0, _, acc) = acc
              | go (v, [], acc) = go (v - 1, [], (v, true) :: acc)
              | go (v, (all as ((w, b) :: r)), acc) =
                  if w = v then go (v - 1, r, (v, b) :: acc)
                  else go (v - 1, all, (v, true) :: acc)
          in SOME (go (n, List.rev m, [])) end
      | _ => NONE
    end

  fun foldModels f z cnf =
    let
      val acc = ref z
      val _ =
        search {cnf = cnf, assumptions = [], projection = [],
                start = noCounts,
                projecting = false, maxDecisions = NONE,
                heuristic = FirstUnassigned, pure = false, track = false,
                onLeaf = fn lf => (acc := f (modelOf lf, !acc); true)}
    in !acc end

  fun allModels cnf = List.rev (foldModels (op ::) [] cnf)

  fun countModels cnf =
    let
      val acc = ref (0 : IntInf.int)
      val _ =
        search {cnf = cnf, assumptions = [], projection = [],
                start = noCounts,
                projecting = false, maxDecisions = NONE,
                heuristic = FirstUnassigned, pure = false, track = true,
                onLeaf = fn ({free, ...} : leaf) =>
                  (acc := !acc + IntInf.pow (2, free); true)}
    in !acc end

  fun projectedModels vs cnf =
    let
      val acc = ref ([] : assignment list)
      fun proj ({vars, lv, pv, ...} : leaf) =
        let
          fun go (j, out) =
            if j < 0 then out
            else
              let val i = Array.sub (pv, j)
              in go (j - 1, (Array.sub (vars, i), Array.sub (lv, 2 * i) = 1) :: out)
              end
        in go (Array.length pv - 1, []) end
      val _ =
        search {cnf = cnf, assumptions = [], projection = vs,
                start = noCounts,
                projecting = true, maxDecisions = NONE,
                heuristic = FirstUnassigned, pure = false, track = false,
                onLeaf = fn lf => (acc := proj lf :: !acc; true)}
    in List.rev (!acc) end

  (* ---------------------------------------------------------------- *)
  (* DIMACS, strictly; solver-output text                              *)

  (* An optional `-` and decimal digits with magnitude <= 2^31-1, and not
     "-0"; anything else is NONE. *)
  fun strictInt t =
    let
      val n = String.size t
      val neg = n > 0 andalso String.sub (t, 0) = #"-"
      val st = if neg then 1 else 0
      fun go (i, acc) =
        if i >= n then SOME acc
        else
          let val c = String.sub (t, i)
          in
            if Char.isDigit c then
              let val d = Char.ord c - 48
              in if acc > (maxVarNo - d) div 10 then NONE
                 else go (i + 1, acc * 10 + d)
              end
            else NONE
          end
    in
      if st >= n then NONE
      else
        case go (st, 0) of
          NONE => NONE
        | SOME m => if neg then (if m = 0 then NONE else SOME (~m)) else SOME m
    end

  (* a token quoted for an error message, cut short if very long *)
  fun quoteTok t =
    if String.size t <= 40 then t else String.substring (t, 0, 40) ^ "..."

  fun dimacsErr (ln, msg) =
    raise Dimacs ("line " ^ Int.toString ln ^ ": " ^ msg)

  fun litText l = if l < 0 then "-" ^ Int.toString (~l) else Int.toString l

  fun parseDimacsStrict text =
    let
      val lines = String.fields (fn c => c = #"\n") text
      fun lit (ln, t) =
        case strictInt t of
          SOME l => l
        | NONE => dimacsErr (ln, "not an integer literal in range: " ^ quoteTok t)
      fun finish (ln, hdr, cur, acc, cnt) =
        case hdr of
          NONE => dimacsErr (ln, "missing p cnf line")
        | SOME (v, c) =>
            if not (List.null cur)
            then dimacsErr (ln, "last clause is not terminated by 0")
            else if cnt <> c
            then dimacsErr (ln, "p line declares " ^ Int.toString c
                                ^ " clauses, found " ^ Int.toString cnt)
            else {numVars = v, numClauses = c, clauses = List.rev acc}
      (* cur: the open clause, reversed.  acc: closed clauses, reversed. *)
      (* Errors found only at the end of the input are reported at its last
         non-blank line (`seen`; line 1 if there is none). *)
      fun go ([], _, seen, hdr, cur, acc, cnt) = finish (seen, hdr, cur, acc, cnt)
        | go (line :: rest, ln, seen, hdr, cur, acc, cnt) =
            case String.tokens isWS line of
              [] => go (rest, ln + 1, seen, hdr, cur, acc, cnt)
            | toks as (t :: _) =>
                if String.sub (t, 0) = #"c"
                then go (rest, ln + 1, ln, hdr, cur, acc, cnt)
                else if t = "%" then finish (ln, hdr, cur, acc, cnt)
                else if String.sub (t, 0) = #"p" then
                  (case hdr of
                     SOME _ => dimacsErr (ln, "repeated p line")
                   | NONE =>
                       (case toks of
                          ["p", "cnf", vs, cs] =>
                            (case (strictInt vs, strictInt cs) of
                               (SOME v, SOME c) =>
                                 if v < 0 orelse c < 0
                                 then dimacsErr (ln, "malformed p cnf line")
                                 else go (rest, ln + 1, ln, SOME (v, c), cur, acc, cnt)
                             | _ => dimacsErr (ln, "malformed p cnf line"))
                        | _ => dimacsErr (ln, "malformed p cnf line")))
                else
                  (case hdr of
                     NONE => dimacsErr (ln, "clause before the p cnf line")
                   | SOME (v, _) =>
                       let
                         fun eat ([], cur, acc, cnt) =
                               go (rest, ln + 1, ln, hdr, cur, acc, cnt)
                           | eat (t :: ts, cur, acc, cnt) =
                               let val l = lit (ln, t)
                               in
                                 if l = 0
                                 then eat (ts, [], List.rev cur :: acc, cnt + 1)
                                 else if abs l > v
                                 then dimacsErr
                                        (ln, "literal " ^ litText l
                                             ^ " exceeds the declared "
                                             ^ Int.toString v ^ " variables")
                                 else eat (ts, l :: cur, acc, cnt)
                               end
                       in eat (toks, cur, acc, cnt) end)
    in go (lines, 1, 1, NONE, [], [], 0) end

  fun toDimacsWith {numVars = n} cnf =
    let
      val () = if n < 0 then raise Malformed "toDimacsWith: negative numVars" else ()
      fun lit l =
        (checkLit "toDimacsWith" l;
         if abs l > n
         then raise Malformed "toDimacsWith: variable above numVars"
         else litText l)
      (* pieces are collected in reverse and concatenated once *)
      fun clause (c, out) =
        "0\n" :: List.foldl (fn (l, out) => " " :: lit l :: out) out c
      val header =
        "p cnf " ^ Int.toString n ^ " " ^ Int.toString (List.length cnf) ^ "\n"
    in String.concat (List.rev (List.foldl clause [header] cnf)) end

  fun toLits (m : assignment) =
    mapT (fn (v, b) =>
            if v <= 0 then raise Malformed "toLits: variable number <= 0"
            else if b then v else ~v)
         m

  fun fromLits ls : assignment =
    mapT (fn l => (checkLit "fromLits" l; (abs l, l > 0))) ls

  fun showResult NONE = "s UNSATISFIABLE\n"
    | showResult (SOME m) =
        let
          (* out: pieces in reverse; col: length of the current line *)
          fun put (t, (out, col)) =
            let val w = String.size t + 1
            in if col + w > 78 then (t :: "\nv " :: out, 1 + w)
               else (t :: " " :: out, col + w)
            end
          val toks = mapT litText (toLits m)
          val (out, _) =
            put ("0", List.foldl put (["v", "s SATISFIABLE\n"], 1) toks)
        in String.concat (List.rev ("\n" :: out)) end

  fun parseResult text =
    let
      val lines = String.fields (fn c => c = #"\n") text
      (* status: 0 none yet, 1 SATISFIABLE, 2 UNSATISFIABLE.
         vals: literals read, reversed.  closed: the final 0 was seen. *)
      fun finish (ln, status, vals, closed) =
        if status = 0 then dimacsErr (ln, "missing s line")
        else if status = 2 then
          (if List.null vals andalso not closed then NONE
           else dimacsErr (ln, "values given with UNSATISFIABLE"))
        else if not (List.null vals) andalso not closed
        then dimacsErr (ln, "values are not terminated by 0")
        else
          let
            val a = Array.fromList (mapT abs vals)
            val () = heapSort (op <) a
            fun dup i =
              i < Array.length a
              andalso (Array.sub (a, i - 1) = Array.sub (a, i) orelse dup (i + 1))
          in
            if dup 1 then dimacsErr (ln, "a variable is listed twice")
            else SOME (fromLits (List.rev vals))
          end
      fun go ([], _, seen, status, vals, closed) = finish (seen, status, vals, closed)
        | go (line :: rest, ln, seen, status, vals, closed) =
            case String.tokens isWS line of
              [] => go (rest, ln + 1, seen, status, vals, closed)
            | t :: ts =>
                if String.sub (t, 0) = #"c"
                then go (rest, ln + 1, ln, status, vals, closed)
                else if t = "s" then
                  if status <> 0 then dimacsErr (ln, "repeated s line")
                  else
                    (case ts of
                       ["SATISFIABLE"] => go (rest, ln + 1, ln, 1, vals, closed)
                     | ["UNSATISFIABLE"] => go (rest, ln + 1, ln, 2, vals, closed)
                     | ["UNKNOWN"] => dimacsErr (ln, "result is UNKNOWN")
                     | _ => dimacsErr (ln, "malformed s line"))
                else if t = "v" then
                  let
                    fun eat ([], vals, closed) =
                          go (rest, ln + 1, ln, status, vals, closed)
                      | eat (t :: ts, vals, closed) =
                          if closed
                          then dimacsErr (ln, "values continue after the final 0")
                          else
                            (case strictInt t of
                               NONE =>
                                 dimacsErr (ln, "not an integer literal in range: "
                                                ^ quoteTok t)
                             | SOME 0 => eat (ts, vals, true)
                             | SOME l => eat (ts, l :: vals, closed))
                  in eat (ts, vals, closed) end
                else dimacsErr (ln, "unexpected line: " ^ quoteTok t)
    in go (lines, 1, 1, 0, [], false) end

  (* ---------------------------------------------------------------- *)
  (* Fresh-variable bookkeeping shared by the encoders                 *)

  fun checkNext (who, next) =
    if next < 1 then raise Malformed (who ^ ": next < 1") else ()

  fun tooMany who =
    raise Malformed (who ^ ": variable number would reach 2^31-1")

  (* A counter handing out next, next+1, ...  The largest number it gives is
     2^31-2, so that the `next` handed back to the caller is still an int
     on every compiler. *)
  fun freshFrom (who, next) =
    let
      val r = ref next
      fun fresh () =
        let val v = !r
        in if v >= maxVarNo then tooMany who else (r := v + 1; v) end
    in (r, fresh) end

  (* ---------------------------------------------------------------- *)
  (* Tseitin                                                           *)

  structure Tseitin =
  struct
    datatype fm =
        Var of int
      | Not of fm
      | And of fm list
      | Or  of fm list
      | Imp of fm * fm
      | Iff of fm * fm
      | Xor of fm * fm

    (* Work items of the explicit stack that replaces recursion on the
       formula.  The int carried around is the polarity of the node:
       1 = used positively, ~1 = negatively, 0 = both. *)
    datatype task =
        Visit of fm * int
      | DoNot
      | DoAnd of int * int      (* arity, polarity *)
      | DoOr of int * int
      | DoIff of int
      | DoXor of int

    (* Post-order walk.  `alg` gives the meaning of each connective over
       values of type 'a; when `pg` is false every polarity is 0. *)
    fun walk {var : int -> 'a, neg : 'a -> 'a,
              conj : int * 'a list -> 'a, disj : int * 'a list -> 'a,
              iff : int * 'a * 'a -> 'a, xor : int * 'a * 'a -> 'a}
             (pg : bool) (f0 : fm, p0 : int) : 'a =
      let
        fun pol p = if pg then p else 0
        fun pushAll (fs, p, rest) =
          List.foldl (fn (f, acc) => Visit (f, p) :: acc) rest (List.rev fs)
        fun take (0, vs, acc) = (acc, vs)
          | take (n, v :: vs, acc) = take (n - 1, vs, v :: acc)
          | take (_, [], _) = raise Fail "Tseitin.walk: value stack underflow"
        fun go ([], [r]) = r
          | go ([], _) = raise Fail "Tseitin.walk: value stack"
          | go (Visit (Var v, _) :: ts, vs) = go (ts, var v :: vs)
          | go (Visit (Not f, p) :: ts, vs) = go (Visit (f, ~p) :: DoNot :: ts, vs)
          | go (Visit (And fs, p) :: ts, vs) =
              go (pushAll (fs, p, DoAnd (List.length fs, p) :: ts), vs)
          | go (Visit (Or fs, p) :: ts, vs) =
              go (pushAll (fs, p, DoOr (List.length fs, p) :: ts), vs)
          | go (Visit (Imp (a, b), p) :: ts, vs) =
              go (Visit (a, ~p) :: DoNot :: Visit (b, p) :: DoOr (2, p) :: ts, vs)
          | go (Visit (Iff (a, b), p) :: ts, vs) =
              go (Visit (a, 0) :: Visit (b, 0) :: DoIff p :: ts, vs)
          | go (Visit (Xor (a, b), p) :: ts, vs) =
              go (Visit (a, 0) :: Visit (b, 0) :: DoXor p :: ts, vs)
          | go (DoNot :: ts, v :: vs) = go (ts, neg v :: vs)
          | go (DoAnd (n, p) :: ts, vs) =
              let val (args, rest) = take (n, vs, [])
              in go (ts, conj (pol p, args) :: rest) end
          | go (DoOr (n, p) :: ts, vs) =
              let val (args, rest) = take (n, vs, [])
              in go (ts, disj (pol p, args) :: rest) end
          | go (DoIff p :: ts, b :: a :: vs) = go (ts, iff (pol p, a, b) :: vs)
          | go (DoXor p :: ts, b :: a :: vs) = go (ts, xor (pol p, a, b) :: vs)
          | go _ = raise Fail "Tseitin.walk: value stack underflow"
      in go ([Visit (f0, pol p0)], []) end

    fun eval env f =
      walk {var = env, neg = not,
            conj = fn (_, bs) => List.all (fn b => b) bs,
            disj = fn (_, bs) => List.exists (fn b => b) bs,
            iff = fn (_, a : bool, b) => a = b,
            xor = fn (_, a : bool, b) => a <> b}
           false (f, 0)

    fun maxVar f =
      walk {var = fn v => v, neg = fn v => v,
            conj = fn (_, vs) => List.foldl Int.max 0 vs,
            disj = fn (_, vs) => List.foldl Int.max 0 vs,
            iff = fn (_, a, b) => Int.max (a, b),
            xor = fn (_, a, b) => Int.max (a, b)}
           false (f, 0)

    (* The encoder state: fresh-variable counter, clauses so far (in
       reverse), and the variable standing for "true" once one is needed. *)
    fun encoder (who, next0) =
      let
        val () = checkNext (who, next0)
        val (nextRef, fresh) = freshFrom (who, next0)
        val out = ref ([] : int list list)
        fun emit c = out := c :: !out
        val tvar = ref 0
        fun truth () =
          if !tvar <> 0 then !tvar
          else let val t = fresh () in tvar := t; emit [t]; t end
        fun var v =
          if v < 1 then raise Malformed (who ^ ": Var number < 1")
          else if v >= next0 then raise Malformed (who ^ ": Var number >= next")
          else v
        (* p >= 0: the gate implies its definition; p <= 0: the converse *)
        fun conj (_, []) = truth ()
          | conj (_, [l]) = l
          | conj (p, ls) =
              let val g = fresh ()
              in
                (if p >= 0 then List.app (fn l => emit [~g, l]) ls else ());
                (if p <= 0 then emit (g :: mapT ~ ls) else ());
                g
              end
        fun disj (_, []) = ~ (truth ())
          | disj (_, [l]) = l
          | disj (p, ls) =
              let val g = fresh ()
              in
                (if p >= 0 then emit (~g :: ls) else ());
                (if p <= 0 then List.app (fn l => emit [g, ~l]) ls else ());
                g
              end
        fun iff (p, a, b) =
          let val g = fresh ()
          in
            (if p >= 0 then (emit [~g, ~a, b]; emit [~g, a, ~b]) else ());
            (if p <= 0 then (emit [g, a, b]; emit [g, ~a, ~b]) else ());
            g
          end
        fun xor (p, a, b) =
          let val g = fresh ()
          in
            (if p >= 0 then (emit [~g, a, b]; emit [~g, ~a, ~b]) else ());
            (if p <= 0 then (emit [g, ~a, b]; emit [g, a, ~b]) else ());
            g
          end
        val alg = {var = var, neg = ~, conj = conj, disj = disj,
                   iff = iff, xor = xor}
      in
        {lit = fn pg => fn (f, p) => walk alg pg (f, p),
         emit = emit,
         done = fn () => (List.rev (!out), !nextRef)}
      end

    fun encodeGen (who, pg) {next} f =
      let
        val {lit, done, ...} = encoder (who, next)
        val root = lit pg (f, 1)
        val (clauses, next') = done ()
      in {clauses = clauses, root = root, next = next'} end

    fun encode arg f = encodeGen ("Tseitin.encode", false) arg f
    fun encodePG arg f = encodeGen ("Tseitin.encodePG", true) arg f

    fun assertGen (who, pg) {next} f =
      let
        val {lit, emit, done} = encoder (who, next)
        (* split top-level conjunctions; each remaining conjunct becomes a
           clause over its disjuncts (a unit clause if it has none) *)
        fun go [] = ()
          | go (And fs :: rest) = go (List.revAppend (List.rev fs, rest))
          | go (Or fs :: rest) =
              (emit (mapT (fn g => lit pg (g, 1)) fs); go rest)
          | go (Imp (a, b) :: rest) =
              (emit [lit pg (Not a, 1), lit pg (b, 1)]; go rest)
          | go (g :: rest) = (emit [lit pg (g, 1)]; go rest)
        val () = go [f]
        val (clauses, next') = done ()
      in {clauses = clauses, next = next'} end

    fun assertFm arg f = assertGen ("Tseitin.assertFm", false) arg f
    fun assertFmPG arg f = assertGen ("Tseitin.assertFmPG", true) arg f
  end

  (* ---------------------------------------------------------------- *)
  (* Cardinality constraints                                           *)

  structure Card =
  struct
    type enc = {next : int} -> int list -> {clauses : cnf, next : int}

    fun checkArgs (who, next, lits) =
      (checkNext (who, next);
       List.app
         (fn l =>
            (checkLit who l;
             if abs l >= next
             then raise Malformed (who ^ ": literal's variable is >= next")
             else ()))
         lits)

    fun atLeastOne {next} lits =
      (checkArgs ("Card.atLeastOne", next, lits);
       {clauses = [lits], next = next})

    (* all pairs (~x, ~y), pushed onto `out` in reverse *)
    fun pairsOnto (lits, out) =
      let
        fun outer ([], out) = out
          | outer (x :: rest, out) =
              outer (rest, List.foldl (fn (y, out) => [~x, ~y] :: out) out rest)
      in outer (lits, out) end

    fun atMostOnePairwise {next} lits =
      (checkArgs ("Card.atMostOnePairwise", next, lits);
       {clauses = List.rev (pairsOnto (lits, [])), next = next})

    (* Sinz, "Towards an Optimal CNF Encoding of Boolean Cardinality
       Constraints", CP 2005: the sequential counter LT(n,k).  Register
       s(i,j), 1 <= i < n, 1 <= j <= k, reads "at least j of x1..xi are
       true".  Clauses are pushed onto `out` in reverse. *)
    fun sinzOnto (who, next, k, lits, out) =
      let
        val x = Vector.fromList lits
        val n = Vector.length x
      in
        if k < 0 then ([] :: out, next)
        else if k >= n then (out, next)
        else if k = 0 then (List.foldl (fn (l, out) => [~l] :: out) out lits, next)
        else
          let
            (* (n-1)*k registers; check the range before numbering them *)
            val last =
              IntInf.fromInt next
              + IntInf.fromInt (n - 1) * IntInf.fromInt k - 1
            val () = if last >= IntInf.fromInt maxVarNo then tooMany who else ()
            fun s (i, j) = next + (i - 1) * k + (j - 1)
            fun xi i = Vector.sub (x, i - 1)
            val out = [~ (xi 1), s (1, 1)] :: out
            fun first (j, out) =
              if j > k then out else first (j + 1, [~ (s (1, j))] :: out)
            val out = first (2, out)
            fun row (i, out) =
              if i >= n then out
              else
                let
                  val out = [~ (xi i), s (i, 1)] :: out
                  val out = [~ (s (i - 1, 1)), s (i, 1)] :: out
                  fun cols (j, out) =
                    if j > k then out
                    else
                      cols (j + 1,
                            [~ (s (i - 1, j)), s (i, j)]
                            :: [~ (xi i), ~ (s (i - 1, j - 1)), s (i, j)]
                            :: out)
                  val out = cols (2, out)
                  val out = [~ (xi i), ~ (s (i - 1, k))] :: out
                in row (i + 1, out) end
            val out = row (2, out)
            val out = [~ (xi n), ~ (s (n - 1, k))] :: out
          in (out, next + (n - 1) * k) end
      end

    fun atMostKWho who k {next} lits =
      let
        val () = checkArgs (who, next, lits)
        val (out, next') = sinzOnto (who, next, k, lits, [])
      in {clauses = List.rev out, next = next'} end

    fun atMostK k arg lits = atMostKWho "Card.atMostK" k arg lits

    fun atLeastKWho who k {next} lits =
      let
        val () = checkArgs (who, next, lits)
        val n = List.length lits
      in
        if k <= 0 then {clauses = [], next = next}
        else if k > n then {clauses = [[]], next = next}
        else
          let val (out, next') = sinzOnto (who, next, n - k, mapT ~ lits, [])
          in {clauses = List.rev out, next = next'} end
      end

    fun atLeastK k arg lits = atLeastKWho "Card.atLeastK" k arg lits

    fun exactlyK k {next} lits =
      let
        val who = "Card.exactlyK"
        val () = checkArgs (who, next, lits)
        val n = List.length lits
      in
        if k < 0 orelse k > n then {clauses = [[]], next = next}
        else
          let
            val (out, next1) = sinzOnto (who, next, k, lits, [])
            val (out, next2) = sinzOnto (who, next1, n - k, mapT ~ lits, out)
          in {clauses = List.rev out, next = next2} end
      end

    fun atMostOneSequential arg lits =
      atMostKWho "Card.atMostOneSequential" 1 arg lits

    (* Klieber and Kwon, "Efficient CNF Encoding for Selecting 1 from N
       Objects", CFV 2007: split into groups of three, give each group a
       commander variable equivalent to the disjunction of its members,
       allow at most one member per group, and repeat on the commanders. *)
    fun atMostOneCommander {next} lits =
      let
        val who = "Card.atMostOneCommander"
        val () = checkArgs (who, next, lits)
        val (nextRef, fresh) = freshFrom (who, next)
        fun group (g, (cmds, out)) =
          case g of
            [x] => (x :: cmds, out)      (* a lone literal commands itself *)
          | _ =>
              let
                val c = fresh ()
                val out = pairsOnto (g, out)
                val out = List.foldl (fn (x, out) => [~x, c] :: out) out g
                val out = (~c :: g) :: out
              in (c :: cmds, out) end
        (* one round: returns the commanders (in order) and the clauses *)
        fun round ([], cmds, out) = (List.rev cmds, out)
          | round (a :: b :: c :: rest, cmds, out) =
              let val (cmds, out) = group ([a, b, c], (cmds, out))
              in round (rest, cmds, out) end
          | round (rest, cmds, out) =
              let val (cmds, out) = group (rest, (cmds, out))
              in (List.rev cmds, out) end
        fun go (ls, len, out) =
          if len <= 3 then pairsOnto (ls, out)
          else
            let val (cmds, out) = round (ls, [], out)
            in go (cmds, (len + 2) div 3, out) end
        val out = go (lits, List.length lits, [])
      in {clauses = List.rev out, next = !nextRef} end

    fun atMostOne arg lits =
      if List.length lits <= 5 then atMostOnePairwise arg lits
      else atMostKWho "Card.atMostOne" 1 arg lits

    fun exactlyOne (arg as {next}) lits =
      let
        val () = checkArgs ("Card.exactlyOne", next, lits)
        val {clauses, next} = atMostOne arg lits
      in {clauses = lits :: clauses, next = next} end

    (* Bailleux and Boufkhad, "Efficient CNF Encoding of Boolean
       Cardinality Constraints", CP 2003: the totalizer.  A binary tree
       over the inputs; each node carries unary outputs o_1..o_m with o_j
       true exactly when at least j inputs below the node are true.  With
       `cap` below the number of inputs, each node keeps only its first
       `cap` outputs, which are still exact.

       Returns the root's outputs, the clauses pushed onto `out` in
       reverse, and the next unused variable.  Recursion depth is the
       tree's height, log2 of the number of inputs. *)
    fun totalizerOnto (who, next, cap, lits, out) =
      let
        val x = Vector.fromList lits
        val (nextRef, fresh) = freshFrom (who, next)
        val acc = ref out
        fun emit c = acc := c :: !acc
        (* outputs of the subtree over inputs lo .. hi-1 *)
        fun build (lo, hi) : int vector =
          if hi - lo = 1 then Vector.fromList [Vector.sub (x, lo)]
          else
            let
              val mid = lo + (hi - lo) div 2
              val a = build (lo, mid)
              val b = build (mid, hi)
              val p = mid - lo           (* inputs under a *)
              val q = hi - mid           (* inputs under b *)
              val sa = Vector.length a
              val sb = Vector.length b
              val so = Int.min (p + q, cap)
              val base = if so > 0 then fresh () else 0
              fun more i = if i >= so then () else (ignore (fresh ()); more (i + 1))
              val () = more 1
              fun o_ j = base + j - 1
              fun a_ i = Vector.sub (a, i - 1)
              fun b_ j = Vector.sub (b, j - 1)
              (* at least i under a and at least j under b: at least i+j *)
              fun up (i, j) =
                if i > sa then ()
                else if j > sb orelse i + j > so then up (i + 1, 0)
                else
                  ((if i + j >= 1 then
                      emit ((if i > 0 then [~ (a_ i)] else [])
                            @ (if j > 0 then [~ (b_ j)] else [])
                            @ [o_ (i + j)])
                    else ());
                   up (i, j + 1))
              (* at most i under a and at most j under b: at most i+j *)
              fun down (i, j) =
                if i > p orelse i + 1 > so then ()
                else if j > q orelse i + j + 1 > so then down (i + 1, 0)
                else
                  (emit ((if i + 1 <= p then [a_ (i + 1)] else [])
                         @ (if j + 1 <= q then [b_ (j + 1)] else [])
                         @ [~ (o_ (i + j + 1))]);
                   down (i, j + 1))
            in
              up (0, 0); down (0, 0);
              Vector.tabulate (so, fn j => o_ (j + 1))
            end
        val outs =
          if Vector.length x = 0 orelse cap <= 0 then Vector.fromList []
          else build (0, Vector.length x)
      in (outs, !acc, !nextRef) end

    fun totalizer {next} lits =
      let
        val who = "Card.totalizer"
        val () = checkArgs (who, next, lits)
        val (outs, out, next') =
          totalizerOnto (who, next, List.length lits, lits, [])
      in
        {clauses = List.rev out,
         outputs = Vector.foldr (op ::) [] outs,
         next = next'}
      end

    fun atMostKTotalizer k {next} lits =
      let
        val who = "Card.atMostKTotalizer"
        val () = checkArgs (who, next, lits)
        val n = List.length lits
      in
        if k < 0 then {clauses = [[]], next = next}
        else if k >= n then {clauses = [], next = next}
        else
          let val (outs, out, next') = totalizerOnto (who, next, k + 1, lits, [])
          in {clauses = List.rev ([~ (Vector.sub (outs, k))] :: out), next = next'}
          end
      end

    fun atLeastKTotalizer k {next} lits =
      let
        val who = "Card.atLeastKTotalizer"
        val () = checkArgs (who, next, lits)
        val n = List.length lits
      in
        if k <= 0 then {clauses = [], next = next}
        else if k > n then {clauses = [[]], next = next}
        else
          let val (outs, out, next') = totalizerOnto (who, next, k, lits, [])
          in {clauses = List.rev ([Vector.sub (outs, k - 1)] :: out), next = next'}
          end
      end

    fun exactlyKTotalizer k {next} lits =
      let
        val who = "Card.exactlyKTotalizer"
        val () = checkArgs (who, next, lits)
        val n = List.length lits
      in
        if k < 0 orelse k > n then {clauses = [[]], next = next}
        else if n = 0 then {clauses = [], next = next}
        else
          let
            val (outs, out, next') =
              totalizerOnto (who, next, Int.min (n, k + 1), lits, [])
            val out = if k >= 1 then [Vector.sub (outs, k - 1)] :: out else out
            val out = if k < n then [~ (Vector.sub (outs, k))] :: out else out
          in {clauses = List.rev out, next = next'} end
      end

    (* Parity by a chain of partial sums: t_1 = x_1 and t_i = t_(i-1) xor
       x_i for 1 < i < n, each definition four clauses; the last link is
       the constraint itself. *)
    fun xorChain parity {next} lits =
      let
        val who = "Card.xorChain"
        val () = checkArgs (who, next, lits)
        val (nextRef, fresh) = freshFrom (who, next)
        fun last (t, x, out) =
          if parity then [~t, ~x] :: [t, x] :: out
          else [~t, x] :: [t, ~x] :: out
        fun go (t, [x], out) = last (t, x, out)
          | go (t, x :: rest, out) =
              let val g = fresh ()
              in go (g, rest,
                     [g, t, ~x] :: [g, ~t, x] :: [~g, ~t, ~x] :: [~g, t, x] :: out)
              end
          | go (_, [], out) = out
        val out =
          case lits of
            [] => if parity then [[]] else []
          | [x] => [[if parity then x else ~x]]
          | x :: rest => go (x, rest, [])
      in {clauses = List.rev out, next = !nextRef} end
  end
end
