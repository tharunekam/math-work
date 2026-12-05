import Mathlib

/-! # A bound for all small differences from representatives of the occupied residues -/

namespace W69ShortGaps

/-- The entry `d` of `D` indexes the positive gap `d+1`. Its original endpoints
in `A` can be arbitrarily large. A finite set covering their residues suffices
to bound the number of distinct positive gaps through the modulus. -/
theorem card_le_square (A : Set ℕ) (W D : Finset ℕ) (N : ℕ)
    (cover : ∀ a ∈ A, ∃ u ∈ W, a ≡ u [MOD N])
    (gaps : ∀ d ∈ D, d < N ∧ ∃ a ∈ A, a+(d+1) ∈ A) :
    D.card ≤ W.card^2 := by
  classical
  have pair (d : D) : ∃ p : (W : Type) × (W : Type),
      p.1.val + (d.val+1) ≡ p.2.val [MOD N] := by
    obtain ⟨a,ha,hb⟩ := (gaps d d.property).2
    obtain ⟨u,hu,he⟩ := cover a ha
    obtain ⟨v,hv,hf⟩ := cover _ hb
    exact ⟨(⟨u,hu⟩,⟨v,hv⟩), (Nat.ModEq.add_right _ he.symm).trans hf⟩
  choose f hf using pair
  have hinj : Function.Injective f := by
    intro i j hij
    have hi := hf i
    rw [hij] at hi
    have hsucc := Nat.ModEq.add_left_cancel' _ (hi.trans (hf j).symm)
    have hmod := Nat.ModEq.add_right_cancel' 1 hsucc
    apply Subtype.ext
    change i.val % N = j.val % N at hmod
    simpa [Nat.mod_eq_of_lt (gaps i i.property).1,
      Nat.mod_eq_of_lt (gaps j j.property).1] using hmod
  simpa [pow_two] using Fintype.card_le_of_injective f hinj

end W69ShortGaps
