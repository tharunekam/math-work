import Mathlib

namespace Fleet661

/-- Three slots: agreement with both incompatible tails forces the two diagonal tails. -/
theorem three_slot_diagonal {α β : Type*} (y₀ y₁ y : α) (z₀ z₁ z : β)
    (hy : y₀ ≠ y₁) (hz : z₀ ≠ z₁)
    (h₁ : y = y₀ ∨ z = z₁) (h₂ : y = y₁ ∨ z = z₀) :
    (y = y₀ ∧ z = z₀) ∨ (y = y₁ ∧ z = z₁) := by
  rcases h₁ with h | h <;> rcases h₂ with k | k
  · exact (hy (h.symm.trans k)).elim
  · exact Or.inl ⟨h, k⟩
  · exact Or.inr ⟨k, h⟩
  · exact (hz (k.symm.trans h)).elim

/-- Opposite tails can intersect only at the common first coordinate. -/
theorem three_slot_opposite_tails {α β γ : Type*}
    (x x' : α) (y₀ y₁ : β) (z₀ z₁ : γ)
    (hy : y₀ ≠ y₁) (hz : z₀ ≠ z₁)
    (h : x = x' ∨ y₀ = y₁ ∨ z₁ = z₀) : x = x' := by
  rcases h with h | h | h
  · exact h
  · exact (hy h).elim
  · exact (hz h.symm).elim

end Fleet661
