(* examples/demo.sml — sml-argumentation demonstration *)

val () =
let
  val line = String.implode (List.tabulate (60, fn _ => #"-"))
  fun section s = print (line ^ "\n" ^ s ^ "\n" ^ line ^ "\n")
  fun pr s = print (s ^ "\n")

  fun extStr s = "{" ^ String.concatWith "," s ^ "}"
  fun setStr xss = "[" ^ String.concatWith ", " (List.map extStr xss) ^ "]"

  fun report (name, af) =
    ( pr ("  " ^ name)
    ; pr ("    grounded : " ^ extStr (Argumentation.grounded af))
    ; pr ("    complete : " ^ setStr (Argumentation.extensions Argumentation.Complete af))
    ; pr ("    preferred: " ^ setStr (Argumentation.extensions Argumentation.Preferred af))
    ; pr ("    stable   : " ^ setStr (Argumentation.extensions Argumentation.Stable af))
    )

  val chain  = Argumentation.mkAF ["a","b","c"] [("a","b"),("b","c")]
  val mutual = Argumentation.mkAF ["a","b"]     [("a","b"),("b","a")]

  fun yn true = "yes" | yn false = "no"
in

  (* ------------------------------------------------------------------ *)
  section "1. Defense chain  a -> b -> c"
  ; report ("AF = ({a,b,c}, {a->b, b->c})", chain)

  (* ------------------------------------------------------------------ *)
  ; section "2. Mutual attack  a <-> b"
  ; report ("AF = ({a,b}, {a->b, b->a})", mutual)

  (* ------------------------------------------------------------------ *)
  ; section "3. Acceptance queries (preferred semantics)"
  ; pr "  defense chain:"
  ; pr ("    credulous(a) = " ^ yn (Argumentation.credulous Argumentation.Preferred chain "a")
        ^ "    skeptical(a) = " ^ yn (Argumentation.skeptical Argumentation.Preferred chain "a"))
  ; pr ("    credulous(b) = " ^ yn (Argumentation.credulous Argumentation.Preferred chain "b")
        ^ "    skeptical(b) = " ^ yn (Argumentation.skeptical Argumentation.Preferred chain "b"))
  ; pr ("    credulous(c) = " ^ yn (Argumentation.credulous Argumentation.Preferred chain "c")
        ^ "    skeptical(c) = " ^ yn (Argumentation.skeptical Argumentation.Preferred chain "c"))
  ; pr "  mutual attack:"
  ; pr ("    credulous(a) = " ^ yn (Argumentation.credulous Argumentation.Preferred mutual "a")
        ^ "    skeptical(a) = " ^ yn (Argumentation.skeptical Argumentation.Preferred mutual "a"))

  (* ------------------------------------------------------------------ *)
  ; section "Done."

end
