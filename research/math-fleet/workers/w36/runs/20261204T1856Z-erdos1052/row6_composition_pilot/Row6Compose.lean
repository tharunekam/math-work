import Row6Checker

/-!
Compositional Boolean checker lemmas. Child checks occur only as theorem
hypotheses, so the proof of a parent does not evaluate its descendant trees.
-/

namespace Row6.CompositionPilot

theorem advance_of_child (P : Params) (L' : Nat) (ws : List Nat) (child : Cert)
    (rts : List Nat) (c n d L : Nat)
    (guard : (decide (L ≤ L') && candOk P rts c L L' ws) = true)
    (child_ok : check P child rts c n d L' = true) :
    check P (.A L' ws child) rts c n d L = true := by
  simpa only [check, child_ok, Bool.and_true] using guard

theorem branch_of_children (P : Params) (S : List Nat) (j b : Nat)
    (left right : Cert) (rts : List Nat) (c n d L : Nat)
    (guard : ((2 ^ b * (P.z ^ j * ThmA.lprod S) == L + 1) &&
      S.all (fun s => rts.contains s) && decide (j ≤ c)) = true)
    (left_ok : check P left
      (rts.filter (fun r => !S.contains r) ++
        (if (P.z ^ P.e + 1) % L == 0 then [] else [L]))
      (c - j) (n * (L + 1)) (d * L) (L + 1) = true)
    (right_ok : check P right rts c n d (L + 1) = true) :
    check P (.K S j b left right) rts c n d L = true := by
  simpa only [check, left_ok, right_ok, Bool.and_true] using guard

end Row6.CompositionPilot

#print axioms Row6.CompositionPilot.advance_of_child
#print axioms Row6.CompositionPilot.branch_of_children
