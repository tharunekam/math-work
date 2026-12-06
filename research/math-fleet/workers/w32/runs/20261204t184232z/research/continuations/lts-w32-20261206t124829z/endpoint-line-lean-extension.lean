import Mathlib

namespace Fleet661

/-- A common neighbor of two fully different three-slot words matches distinct slots. -/
theorem endpoint_line_neighborhood {α β γ : Type*}
    (a₀ a₁ x : α) (b₀ b₁ y : β) (c₀ c₁ z : γ)
    (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁) (hc : c₀ ≠ c₁) :
    ((x = a₀ ∨ y = b₀ ∨ z = c₀) ∧ (x = a₁ ∨ y = b₁ ∨ z = c₁)) ↔
    ((x = a₀ ∧ y = b₁) ∨ (x = a₀ ∧ z = c₁) ∨
     (y = b₀ ∧ x = a₁) ∨ (y = b₀ ∧ z = c₁) ∨
     (z = c₀ ∧ x = a₁) ∨ (z = c₀ ∧ y = b₁)) := by
  constructor
  · rintro ⟨h | h | h, k | k | k⟩
    · exact (ha (h.symm.trans k)).elim
    · exact Or.inl ⟨h, k⟩
    · exact Or.inr (Or.inl ⟨h, k⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, k⟩))
    · exact (hb (h.symm.trans k)).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, k⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, k⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, k⟩))))
    · exact (hc (h.symm.trans k)).elim
  · tauto

/-- Inclusion-exclusion for the six lines. -/
theorem endpoint_line_count (a b c : ℤ) :
    a*b*c - 2*(a-1)*(b-1)*(c-1) + (a-2)*(b-2)*(c-2) = 2*(a+b+c)-6 := by
  ring

end Fleet661
