(*  test.sml — comprehensive test suite for sml-argumentation
    Written BEFORE the implementation (TDD).

    Covers the standard Dung textbook frameworks and semantics:

      1. Helpers: mkAF, attackedBy, attackersOf, conflictFree, defends,
         characteristic, admissible.
      2. Empty AF.
      3. Single unattacked argument.
      4. Single self-attacker.
      5. Two arguments, mutual attack.
      6. Three-cycle a -> b -> c -> a.
      7. Defense chain a -> b -> c.
      8. grounded uniqueness across the two engines.
      9. AGREEMENT (flagship): Label.<sem> = Sat.<sem> for every AF/semantics,
         and `extensions sem af` returns that common value without raising.
     10. Acceptance queries: credulous / skeptical.

    Every textbook expected value below is a standard Dung result.
*)

structure Tests =
struct
  open Harness

  (* ------------------------------------------------------------------ helpers *)

  (* canonical: each extension sorted+deduped, set of extensions sorted *)
  fun sortStrs xs =
    let
      fun ins (x, []) = [x]
        | ins (x, y::ys) =
            (case String.compare (x, y) of
                 LESS    => x :: y :: ys
               | EQUAL   => y :: ys
               | GREATER => y :: ins (x, ys))
    in List.foldr ins [] xs end

  fun cmpList ([], []) = EQUAL
    | cmpList ([], _)  = LESS
    | cmpList (_, [])  = GREATER
    | cmpList (x::xs, y::ys) =
        (case String.compare (x, y) of EQUAL => cmpList (xs, ys) | c => c)

  fun sortSet (xss : string list list) =
    let
      val each = List.map sortStrs xss
      fun ins (x, []) = [x]
        | ins (x, y::ys) =
            (case cmpList (x, y) of
                 LESS    => x :: y :: ys
               | EQUAL   => y :: ys
               | GREATER => y :: ins (x, ys))
    in List.foldr ins [] each end

  fun checkSet name (expected, actual) =
    checkEq name (sortSet expected, sortSet actual)

  val A = Argumentation.mkAF

  (* the test corpus: (name, af) *)
  val afEmpty   = A [] []
  val afSingle  = A ["a"] []
  val afSelf    = A ["a"] [("a","a")]
  val afMutual  = A ["a","b"] [("a","b"),("b","a")]
  val afCycle3  = A ["a","b","c"] [("a","b"),("b","c"),("c","a")]
  val afChain   = A ["a","b","c"] [("a","b"),("b","c")]

  val corpus =
    [ ("empty",   afEmpty)
    , ("single",  afSingle)
    , ("self",    afSelf)
    , ("mutual",  afMutual)
    , ("cycle3",  afCycle3)
    , ("chain",   afChain)
    ]

  fun semName Argumentation.Grounded  = "grounded"
    | semName Argumentation.Complete  = "complete"
    | semName Argumentation.Preferred = "preferred"
    | semName Argumentation.Stable    = "stable"

  fun labelSem Argumentation.Grounded  af = [Argumentation.Label.grounded af]
    | labelSem Argumentation.Complete  af = Argumentation.Label.complete af
    | labelSem Argumentation.Preferred af = Argumentation.Label.preferred af
    | labelSem Argumentation.Stable    af = Argumentation.Label.stable af

  fun satSem Argumentation.Grounded  af = [Argumentation.Sat.grounded af]
    | satSem Argumentation.Complete  af = Argumentation.Sat.complete af
    | satSem Argumentation.Preferred af = Argumentation.Sat.preferred af
    | satSem Argumentation.Stable    af = Argumentation.Sat.stable af

  (* ------------------------------------------------------------------ 1. helpers *)
  fun testHelpers () =
  ( section "Helpers"
  (* attackedBy / attackersOf *)
  ; checkStringList "attackedBy {a} in chain" (["b"], Argumentation.attackedBy afChain ["a"])
  ; checkStringList "attackedBy {a,b} in chain" (["b","c"], sortStrs (Argumentation.attackedBy afChain ["a","b"]))
  ; checkStringList "attackersOf {b} in chain" (["a"], Argumentation.attackersOf afChain ["b"])
  ; checkStringList "attackersOf {c} in chain" (["b"], Argumentation.attackersOf afChain ["c"])
  ; checkStringList "attackedBy {} empty" ([], Argumentation.attackedBy afChain [])
  (* conflictFree *)
  ; checkBool "cf {a,c} chain"      (true,  Argumentation.conflictFree afChain ["a","c"])
  ; checkBool "cf {a,b} chain"      (false, Argumentation.conflictFree afChain ["a","b"])
  ; checkBool "cf {} mutual"        (true,  Argumentation.conflictFree afMutual [])
  ; checkBool "cf {a,b} mutual"     (false, Argumentation.conflictFree afMutual ["a","b"])
  ; checkBool "cf {a} self"         (false, Argumentation.conflictFree afSelf ["a"])
  ; checkBool "cf {} self"          (true,  Argumentation.conflictFree afSelf [])
  (* defends *)
  ; checkBool "{a} defends a chain" (true,  Argumentation.defends afChain ["a"] "a")
  ; checkBool "{a} defends c chain" (true,  Argumentation.defends afChain ["a"] "c")
  ; checkBool "{} defends c chain"  (false, Argumentation.defends afChain [] "c")
  ; checkBool "{} defends a chain"  (true,  Argumentation.defends afChain [] "a")  (* a unattacked *)
  ; checkBool "{a} defends b chain" (false, Argumentation.defends afChain ["a"] "b")
  (* characteristic *)
  ; checkStringList "F({}) chain = {a}"   (["a"],     sortStrs (Argumentation.characteristic afChain []))
  ; checkStringList "F({a}) chain = {a,c}" (["a","c"], sortStrs (Argumentation.characteristic afChain ["a"]))
  ; checkStringList "F({}) mutual = {}"   ([],        sortStrs (Argumentation.characteristic afMutual []))
  (* admissible *)
  ; checkBool "adm {} mutual"        (true,  Argumentation.admissible afMutual [])
  ; checkBool "adm {a} mutual"       (true,  Argumentation.admissible afMutual ["a"])
  ; checkBool "adm {a,b} mutual"     (false, Argumentation.admissible afMutual ["a","b"])
  ; checkBool "adm {a,c} chain"      (true,  Argumentation.admissible afChain ["a","c"])
  ; checkBool "adm {c} chain"        (false, Argumentation.admissible afChain ["c"])  (* c undefended *)
  )

  (* ------------------------------------------------------------------ 2. empty AF *)
  fun testEmpty () =
  ( section "Empty AF"
  ; checkStringList "grounded"  ([], Argumentation.Label.grounded afEmpty)
  ; checkSet "complete"  ([[]], Argumentation.Label.complete afEmpty)
  ; checkSet "preferred" ([[]], Argumentation.Label.preferred afEmpty)
  ; checkSet "stable"    ([[]], Argumentation.Label.stable afEmpty)
  )

  (* ------------------------------------------------------------------ 3. single unattacked *)
  fun testSingle () =
  ( section "Single unattacked argument"
  ; checkStringList "grounded"  (["a"], Argumentation.Label.grounded afSingle)
  ; checkSet "complete"  ([["a"]], Argumentation.Label.complete afSingle)
  ; checkSet "preferred" ([["a"]], Argumentation.Label.preferred afSingle)
  ; checkSet "stable"    ([["a"]], Argumentation.Label.stable afSingle)
  )

  (* ------------------------------------------------------------------ 4. self-attacker *)
  fun testSelf () =
  ( section "Single self-attacker"
  ; checkStringList "grounded"  ([], Argumentation.Label.grounded afSelf)
  ; checkSet "complete"  ([[]], Argumentation.Label.complete afSelf)
  ; checkSet "preferred" ([[]], Argumentation.Label.preferred afSelf)
  ; checkSet "stable"    ([], Argumentation.Label.stable afSelf)
  )

  (* ------------------------------------------------------------------ 5. mutual attack *)
  fun testMutual () =
  ( section "Two arguments, mutual attack"
  ; checkStringList "grounded"  ([], Argumentation.Label.grounded afMutual)
  ; checkSet "complete"  ([[],["a"],["b"]], Argumentation.Label.complete afMutual)
  ; checkSet "preferred" ([["a"],["b"]], Argumentation.Label.preferred afMutual)
  ; checkSet "stable"    ([["a"],["b"]], Argumentation.Label.stable afMutual)
  )

  (* ------------------------------------------------------------------ 6. three-cycle *)
  fun testCycle3 () =
  ( section "Three-cycle a->b->c->a"
  ; checkStringList "grounded"  ([], Argumentation.Label.grounded afCycle3)
  ; checkSet "complete"  ([[]], Argumentation.Label.complete afCycle3)
  ; checkSet "preferred" ([[]], Argumentation.Label.preferred afCycle3)
  ; checkSet "stable"    ([], Argumentation.Label.stable afCycle3)
  )

  (* ------------------------------------------------------------------ 7. defense chain *)
  fun testChain () =
  ( section "Defense chain a->b->c"
  ; checkStringList "grounded"  (["a","c"], Argumentation.Label.grounded afChain)
  ; checkSet "complete"  ([["a","c"]], Argumentation.Label.complete afChain)
  ; checkSet "preferred" ([["a","c"]], Argumentation.Label.preferred afChain)
  ; checkSet "stable"    ([["a","c"]], Argumentation.Label.stable afChain)
  )

  (* ------------------------------------------------------------------ 8. grounded uniqueness across engines *)
  fun testGroundedAgree () =
  ( section "grounded: Label = Sat = grounded"
  ; List.app (fn (nm, af) =>
      let
        val g1 = sortStrs (Argumentation.Label.grounded af)
        val g2 = sortStrs (Argumentation.Sat.grounded af)
        val g3 = sortStrs (Argumentation.grounded af)
      in
        checkStringList ("Label=Sat " ^ nm) (g1, g2)
      ; checkStringList ("Label=grounded " ^ nm) (g1, g3)
      end) corpus
  )

  (* ------------------------------------------------------------------ 9. AGREEMENT flagship *)
  fun testAgreement () =
  ( section "AGREEMENT: Label = Sat = extensions (all AFs, all semantics)"
  ; List.app (fn (nm, af) =>
      List.app (fn sem =>
        let
          val a = sortSet (labelSem sem af)
          val b = sortSet (satSem sem af)
          val c = sortSet (Argumentation.extensions sem af
                            handle Argumentation.Disagree m =>
                              (print ("  DISAGREE: " ^ m ^ "\n"); [["__disagree__"]]))
        in
          checkSet ("Label=Sat " ^ nm ^ "/" ^ semName sem) (a, b)
        ; checkSet ("extensions " ^ nm ^ "/" ^ semName sem) (a, c)
        end)
        [Argumentation.Grounded, Argumentation.Complete,
         Argumentation.Preferred, Argumentation.Stable])
      corpus
  )

  (* ------------------------------------------------------------------ 10. acceptance queries *)
  fun testAcceptance () =
  ( section "Acceptance: credulous / skeptical"
  (* mutual attack under preferred: {a},{b}. both credulously accepted,
     neither skeptically. *)
  ; checkBool "cred pref a (mutual)" (true,  Argumentation.credulous Argumentation.Preferred afMutual "a")
  ; checkBool "cred pref b (mutual)" (true,  Argumentation.credulous Argumentation.Preferred afMutual "b")
  ; checkBool "skep pref a (mutual)" (false, Argumentation.skeptical Argumentation.Preferred afMutual "a")
  ; checkBool "skep pref b (mutual)" (false, Argumentation.skeptical Argumentation.Preferred afMutual "b")
  (* defense chain under preferred: only {a,c}. a,c skeptically accepted; b not credulous. *)
  ; checkBool "skep pref a (chain)" (true,  Argumentation.skeptical Argumentation.Preferred afChain "a")
  ; checkBool "skep pref c (chain)" (true,  Argumentation.skeptical Argumentation.Preferred afChain "c")
  ; checkBool "cred pref b (chain)" (false, Argumentation.credulous Argumentation.Preferred afChain "b")
  ; checkBool "cred pref a (chain)" (true,  Argumentation.credulous Argumentation.Preferred afChain "a")
  (* grounded acceptance: chain grounded = {a,c} *)
  ; checkBool "cred grounded a (chain)" (true,  Argumentation.credulous Argumentation.Grounded afChain "a")
  ; checkBool "skep grounded c (chain)" (true,  Argumentation.skeptical Argumentation.Grounded afChain "c")
  ; checkBool "cred grounded b (chain)" (false, Argumentation.credulous Argumentation.Grounded afChain "b")
  (* skeptical over EMPTY set of extensions is vacuously true: cycle3 has no stable *)
  ; checkBool "skep stable a (cycle3, no exts -> vacuous true)"
              (true, Argumentation.skeptical Argumentation.Stable afCycle3 "a")
  ; checkBool "cred stable a (cycle3, no exts -> false)"
              (false, Argumentation.credulous Argumentation.Stable afCycle3 "a")
  )

  (* ------------------------------------------------------------------ 11. unknown arguments *)
  fun raisesArg name f =
    (ignore (f ()); false) handle Argumentation.Arg a => a = name | _ => false

  fun testUnknown () =
  ( section "Unknown argument names raise Arg"
  ; check "skeptical, no extensions"
      (raisesArg "zzz" (fn () => Argumentation.skeptical Argumentation.Stable afCycle3 "zzz"))
  ; check "credulous"
      (raisesArg "zzz" (fn () => Argumentation.credulous Argumentation.Preferred afMutual "zzz"))
  ; check "defends"
      (raisesArg "zzz" (fn () => Argumentation.defends afChain ["a"] "zzz"))
  )

  (* ------------------------------------------------------------------ 12. records built without mkAF *)
  fun testRaw () =
    let
      val raw = { args = ["b","a","b"], attacks = [("x","a"),("a","b"),("b","y")] }
      val made = A (#args raw) (#attacks raw)
    in
      section "Hand-built records behave like mkAF"
    ; checkStringList "grounded ignores a dangling attacker"
        (["a"], Argumentation.grounded { args = ["a"], attacks = [("x","a")] })
    ; checkStringList "grounded" (["a"], Argumentation.grounded raw)
    ; List.app (fn sem =>
        checkEq ("extensions " ^ semName sem)
          (Argumentation.extensions sem made, Argumentation.extensions sem raw))
        [Argumentation.Grounded, Argumentation.Complete,
         Argumentation.Preferred, Argumentation.Stable]
    ; checkBool "defends" (true, Argumentation.defends raw [] "a")
    ; checkBool "admissible" (true, Argumentation.admissible raw ["a"])
    ; checkStringList "characteristic" (["a"], Argumentation.characteristic raw [])
    ; checkStringList "attackersOf" ([], Argumentation.attackersOf raw ["a"])
    ; checkStringList "attackedBy" ([], Argumentation.attackedBy raw ["b"])
    end

  (* ------------------------------------------------------------------ 13. the CNF encodings *)
  (* the framework on `names` whose attack matrix is the binary digits of k *)
  fun fromBits names k =
    let
      val pairs = List.concat (List.map (fn a => List.map (fn b => (a, b)) names) names)
      fun pick ([], _) = []
        | pick (p :: ps, k) =
            if k mod 2 = 1 then p :: pick (ps, k div 2) else pick (ps, k div 2)
    in A names (pick (pairs, k)) end

  fun testEncodings () =
    let
      fun agree sem af = labelSem sem af = satSem sem af
      fun sweep names count sem =
        List.all (fn k => agree sem (fromBits names k)) (List.tabulate (count, fn k => k))
      fun both sem =
        ( check ("Label=Sat on all 2-argument frameworks/" ^ semName sem)
            (sweep ["a","b"] 16 sem)
        ; check ("Label=Sat on all 3-argument frameworks/" ^ semName sem)
            (sweep ["a","b","c"] 512 sem) )
      (* Filtering the conflict-free sets would have to visit all 2^16 here. *)
      val names = List.tabulate (16, fn i => "a" ^ StringCvt.padLeft #"0" 2 (Int.toString i))
      val isolated = A names []
    in
      section "CNF encodings of complete and stable"
    ; List.app both [Argumentation.Grounded, Argumentation.Complete,
                     Argumentation.Preferred, Argumentation.Stable]
    ; checkSet "Sat.complete, 16 isolated arguments" ([names], Argumentation.Sat.complete isolated)
    ; checkSet "Sat.stable, 16 isolated arguments" ([names], Argumentation.Sat.stable isolated)
    end

  (* ------------------------------------------------------------------ main runner *)
  fun runAll () =
  ( testHelpers ()
  ; testEmpty ()
  ; testSingle ()
  ; testSelf ()
  ; testMutual ()
  ; testCycle3 ()
  ; testChain ()
  ; testGroundedAgree ()
  ; testAgreement ()
  ; testAcceptance ()
  ; testUnknown ()
  ; testRaw ()
  ; testEncodings ()
  ; Harness.run ()
  )

  val run = runAll
end
