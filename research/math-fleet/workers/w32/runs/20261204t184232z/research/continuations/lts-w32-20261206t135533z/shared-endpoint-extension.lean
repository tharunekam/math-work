import Mathlib

namespace Fleet661

/-- Two endpoint words with one shared slot: the common neighbor is a star or a crossed tail. -/
theorem shared_endpoint_cover (s : Prop) {α β : Type*}
    (a₀ a₁ x : α) (b₀ b₁ y : β) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁) :
    ((s ∨ x = a₀ ∨ y = b₀) ∧ (s ∨ x = a₁ ∨ y = b₁)) ↔
      s ∨ (x = a₀ ∧ y = b₁) ∨ (x = a₁ ∧ y = b₀) := by
  have hx : ¬ (x = a₀ ∧ x = a₁) := fun h => ha (h.1.symm.trans h.2)
  have hy : ¬ (y = b₀ ∧ y = b₁) := fun h => hb (h.1.symm.trans h.2)
  tauto

/-- Count the star and the two disjoint crossed tails outside it. -/
theorem shared_endpoint_count (a b c : ℤ) :
    a*b*c - 2*(a-1)*(b-1)*(c-1) + (a-1)*(b-2)*(c-2) =
      b*c + 2*(a-1) := by
  ring

end Fleet661
