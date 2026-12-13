import Mathlib

namespace Fleet661.RookAlternatives

theorem common_row_cross {X Y : Type*} (x u : X) (y z v : Y) (hne : y ≠ z) :
    ((u = x ∨ v = y) ∧ (u = x ∨ v = z)) ↔ u = x := by
  constructor
  · rintro ⟨h₁,h₂⟩
    rcases h₁ with h₁ | h₁
    · exact h₁
    · rcases h₂ with h₂ | h₂
      · exact h₂
      · exact False.elim (hne (h₁.symm.trans h₂))
  · intro h
    exact ⟨Or.inl h, Or.inl h⟩

theorem opposite_corner_cross {X Y : Type*} (x u a : X) (y v b : Y)
    (hx : x ≠ u) (hy : y ≠ v) :
    ((a = x ∨ b = y) ∧ (a = u ∨ b = v)) ↔
      ((a = x ∧ b = v) ∨ (a = u ∧ b = y)) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    rcases h₁ with h₁ | h₁
    · rcases h₂ with h₂ | h₂
      · exact False.elim (hx (h₁.symm.trans h₂))
      · exact Or.inl ⟨h₁,h₂⟩
    · rcases h₂ with h₂ | h₂
      · exact Or.inr ⟨h₂,h₁⟩
      · exact False.elim (hy (h₁.symm.trans h₂))
  · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
    · exact ⟨Or.inl h₁, Or.inr h₂⟩
    · exact ⟨Or.inr h₂, Or.inl h₁⟩

end Fleet661.RookAlternatives
