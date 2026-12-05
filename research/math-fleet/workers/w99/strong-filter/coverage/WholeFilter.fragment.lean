namespace W99.StrongFilter.W43
open SevenHigh W99.ResidualScreen

/-- Deleting additional composite candidates preserves every accepted certificate. -/
theorem tree_of_zero (f : Nat → Bool) (holes : List (List Nat × Nat)) :
    ∀ (fuel : Nat) (x : List Nat) (n : Nat) (tree : SharpCert),
      SevenHighStrong.sharpCheckWith zeroScreen holes fuel x n tree = true →
      SevenHighStrong.sharpCheckWith f holes fuel x n tree = true := by
  intro fuel
  induction fuel with
  | zero => intro x n tree h; exact h
  | succ fuel ih =>
    intro x n tree h
    cases tree with
    | cut => exact h
    | node u v bs =>
      simp only [SevenHighStrong.sharpCheckWith] at h ⊢
      obtain ⟨hg, hb⟩ := Bool.and_eq_true_iff.mp h
      refine Bool.and_eq_true_iff.mpr ⟨withScreen_of_zero f x u v hg, ?_⟩
      rcases Bool.or_eq_true_iff.mp hb with hsame | hstep
      · exact Bool.or_eq_true_iff.mpr (Or.inl hsame)
      · obtain ⟨hc, hchildren⟩ := Bool.and_eq_true_iff.mp hstep
        apply Bool.or_eq_true_iff.mpr
        right
        refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
        · apply List.all_eq_true.mpr
          intro p hp
          rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hc p hp) with rejected | child
          · apply Bool.or_eq_true_iff.mpr
            left
            rw [skip_or f, rejected]
            rfl
          · exact Bool.or_eq_true_iff.mpr (Or.inr child)
        · apply List.all_eq_true.mpr
          intro b hb
          exact ih (b.1 :: x) (b.1+1) b.2 (List.all_eq_true.mp hchildren b hb)

theorem actual_tree (holes : List (List Nat × Nat)) :
    ∀ (fuel : Nat) (x : List Nat) (n : Nat) (tree : SharpCert),
      SevenHighStrong.sharpCheckWith Row6.FermatComposite.composite235 holes fuel x n tree =
      SevenHighStrong.sharpCheck holes fuel x n tree := by
  intro fuel
  induction fuel with
  | zero => intro x n tree; rfl
  | succ fuel ih =>
    intro x n tree
    cases tree with
    | cut => rfl
    | node u v bs =>
      simp only [SevenHighStrong.sharpCheckWith, SevenHighStrong.sharpCheck, ih] <;> rfl

theorem production_tree_of_zero (holes : List (List Nat × Nat)) (fuel : Nat)
    (x : List Nat) (n : Nat) (tree : SharpCert)
    (h : SevenHighStrong.sharpCheckWith zeroScreen holes fuel x n tree = true) :
    SevenHighStrong.sharpCheck holes fuel x n tree = true := by
  rw [← actual_tree]
  exact tree_of_zero Row6.FermatComposite.composite235 holes fuel x n tree h

#print axioms production_tree_of_zero
end W99.StrongFilter.W43
