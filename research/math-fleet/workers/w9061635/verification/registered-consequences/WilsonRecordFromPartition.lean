import A059958NumericComplete
import RecordConsequences

namespace A059958Core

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

end A059958Core

theorem OMA.solution : OMA.R_oeis_a059958_R1_H2_R1.H2 :=
  A059958Core.transferRegistered A059958Partitions.complete

namespace A059958Record

theorem verified_maximum_through_witness :
    (∀ m : ℕ, 1 ≤ m → m ≤ witness → (m * (m + 1)).primeFactors.card ≤ 23) ∧
      (witness * (witness + 1)).primeFactors.card = 23 :=
  maximum_through_witness OMA.solution

theorem verified_higher_thresholds (n : ℕ) (hn : 24 ≤ n) :
    witness < OMA.S_oeis_a059958.a n :=
  all_higher_thresholds_exceed_witness OMA.solution n hn

theorem verified_wilson_at_twenty_three :
    OMA.S_oeis_a059958.a 23 = OMA.S_oeis_a059958.base 23 - 1 :=
  wilson_at_twenty_three OMA.solution

end A059958Record

#print axioms A059958Partitions.complete
#print axioms A059958Core.transferRegistered
#print axioms OMA.solution
#print axioms A059958Record.verified_maximum_through_witness
#print axioms A059958Record.verified_higher_thresholds
#print axioms A059958Record.verified_wilson_at_twenty_three
