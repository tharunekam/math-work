import W96TwoStrideInfinite

/-! Matched progression peaks persist after bounded changes to a set. This gives
exact prescribed initial segments in the infinite two-stride construction. -/

namespace W96TwoStrideInfinite

/-- Retaining a tail of the original set preserves all matched-block estimates. -/
theorem matched_of_tail {A B : Set ℕ} {cut : ℕ} (tail : ∀ x ∈ A, cut < x → x ∈ B)
    (peaks : ∀ j, Matched A j) (j : ℕ) : Matched B j := by
  obtain ⟨p, u, c, E, prime, hp, hu, gap, box, pos, loss, marks⟩ := peaks (max j cut)
  have hj : j ≤ max j cut := le_max_left _ _
  have hcut : cut < u := lt_of_le_of_lt (le_max_right _ _) hu
  refine ⟨p, u, c, E, prime, lt_of_le_of_lt hj hp, lt_of_le_of_lt hj hu,
    gap, box, pos, (Nat.mul_le_mul_right (p-E.card) hj).trans loss, ?_⟩
  intro x hx
  exact ⟨tail _ (marks x hx).1 (lt_of_lt_of_le hcut (Nat.le_add_right _ _)),
    tail _ (marks x hx).2 (lt_of_lt_of_le hcut (Nat.le_add_right _ _))⟩

/-- The infinite witness has precisely the requested marks through an arbitrary
finite cutoff and contains every prescribed mark, including marks beyond it. -/
theorem infinite_matched_exact (F : Finset ℕ) (sidF : IsSidon (F : Set ℕ)) (cut : ℕ) :
    ∃ B : Set ℕ, (F : Set ℕ) ⊆ B ∧ (∀ x ≤ cut, x ∈ B ↔ x ∈ F) ∧
      B.Infinite ∧ IsSidon B ∧ ∀ j, Matched B j := by
  obtain ⟨A, sub, _, sidA, peaks⟩ := infinite_matched F sidF
  let B : Set ℕ := fun x => x ∈ F ∨ (x ∈ A ∧ cut < x)
  have incl : B ⊆ A := by
    rintro x (hx | ⟨hx, _⟩)
    · exact sub hx
    · exact hx
  have hb : ∀ j, Matched B j :=
    matched_of_tail (A := A) (B := B) (cut := cut) (fun _ hx high => Or.inr ⟨hx,high⟩) peaks
  refine ⟨B, fun _ hx => Or.inl hx, ?_, ?_, Set.IsSidon.subset sidA incl, hb⟩
  · intro x low
    constructor
    · rintro (hx | ⟨_, high⟩)
      · exact hx
      · exact (not_lt_of_ge low high).elim
    · exact Or.inl
  · intro fin
    obtain ⟨m, bound⟩ := fin.bddAbove
    obtain ⟨_, u, _, E, _, _, high, _, _, nonempty, _, marks⟩ := hb m
    obtain ⟨x, hx⟩ := nonempty
    have small : u+x ≤ m := bound (marks x hx).1
    omega

end W96TwoStrideInfinite
