import W117ExactSixRedOriginal

namespace W117ExactGuardSixRed
theorem red_excluded (f : Nat → Bool) (hf : Green17Bridge.counterexampleCNF.eval f = true)
    (hr : ∀ x ∈ reds, f x = true) : False :=
  original f hf hr (by simp [blues])
private theorem included_seven : reds.all (fun x => decide (x ∈ ([110,170,203,229,248,254,261] : List Nat))) = true := by decide +kernel
theorem seven_red_excluded (f : Nat → Bool) (hf : Green17Bridge.counterexampleCNF.eval f = true)
    (hr : ∀ x ∈ ([110,170,203,229,248,254,261] : List Nat), f x = true) : False := by
  apply red_excluded f hf
  intro x hx
  exact hr x (of_decide_eq_true (List.all_eq_true.mp included_seven x hx))
private theorem included_eight : reds.all (fun x => decide (x ∈ ([110,122,170,203,229,248,254,261] : List Nat))) = true := by decide +kernel
theorem eight_red_excluded (f : Nat → Bool) (hf : Green17Bridge.counterexampleCNF.eval f = true)
    (hr : ∀ x ∈ ([110,122,170,203,229,248,254,261] : List Nat), f x = true) : False := by
  apply red_excluded f hf
  intro x hx
  exact hr x (of_decide_eq_true (List.all_eq_true.mp included_eight x hx))
end W117ExactGuardSixRed
#print axioms W117ExactGuardSixRed.red_excluded
#print axioms W117ExactGuardSixRed.seven_red_excluded
#print axioms W117ExactGuardSixRed.eight_red_excluded
