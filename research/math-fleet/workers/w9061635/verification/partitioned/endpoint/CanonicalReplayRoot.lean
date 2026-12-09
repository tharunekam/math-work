import OMAReductions.R_oeis_a059958_R1_H2_R1
import Part175

namespace RecordSearch

private theorem transferEval {f g : Nat → List Nat → Nat → Nat → Bool}
    {b c k v : Nat} {xs ys : List Nat}
    (hf : f = g) (hb : b = c) (hs : xs = ys)
    (h : g c ys k v = true) : f b xs k v = true := by
  cases hf
  cases hb
  cases hs
  exact h

set_option maxHeartbeats 5000 in
theorem transferRegistered
    (h : reject cap allowed 24 1 = true) : OMA.R_oeis_a059958_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a059958_R1_H2_R1.H2
  apply transferEval (g := reject) (c := cap) (ys := allowed) (k := 24) (v := 1) _ _ _ h
  · funext bound xs k acc
    induction xs generalizing k acc with
    | nil => cases k <;> rfl'
    | cons p rest ih =>
      cases k with
      | zero => rfl'
      | succ k =>
        by_cases cut : bound < acc * ((p :: rest).take (k+1)).prod
        · change (if _ then true else _ && _) = (if _ then true else _ && _)
          rw [if_pos cut, if_pos cut]
        · change (if _ then true else _ && _) = (if _ then true else _ && _)
          rw [if_neg cut, if_neg cut, ih k (acc*p), ih (k+1) acc]
  all_goals rfl

end RecordSearch

theorem OMA.solution : OMA.R_oeis_a059958_R1_H2_R1.H2 :=
  RecordSearch.transferRegistered SearchPartitions.complete

#print axioms OMA.solution
