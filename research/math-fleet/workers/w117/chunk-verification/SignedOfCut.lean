import PureCut

namespace GreenHitting

private theorem oneBlueOK {f : Nat → Bool} {s : State} (h : s.OK f) {x : Nat}
    (hx : f x = false) : (blue s x).OK f := by
  refine ⟨h.1, ?_⟩
  intro j hj
  change (s.blue ||| 2 ^ x).testBit j = true at hj
  rw [Nat.testBit_or, Bool.or_eq_true] at hj
  rcases hj with hj | hj
  · exact h.2 j hj
  · simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hj
    simpa [← hj] using hx

private theorem manyBlueOK {f : Nat → Bool} (xs : List Nat) (s : State) (hs : s.OK f)
    (hb : ∀ x ∈ xs, f x = false) : (xs.foldl blue s).OK f := by
  induction xs generalizing s with
  | nil => exact hs
  | cons x xs ih =>
      exact ih (blue s x) (oneBlueOK hs (hb x (by simp))) (fun y hy => hb y (by simp [hy]))

theorem signedOfCut {f : Nat → Bool} (hn : NoTriple f) (hi : initial.OK f) (s : State)
    (reds blues : List Nat) (hstate : same (blues.foldl blue (assumeRed reds)) s = true)
    (hbad : ¬s.OK f) (hr : ∀ x ∈ reds, f x = true) : ∃ y ∈ blues, f y = true := by
  apply Classical.byContradiction
  intro h
  have hb : ∀ x ∈ blues, f x = false := fun x hx =>
    Bool.eq_false_iff.mpr (fun hxr => h ⟨x, hx, hxr⟩)
  exact hbad ((same_eq hstate) ▸ manyBlueOK blues _ (assume_ok hn hi reds hr) hb)

end GreenHitting

#print axioms GreenHitting.signedOfCut
