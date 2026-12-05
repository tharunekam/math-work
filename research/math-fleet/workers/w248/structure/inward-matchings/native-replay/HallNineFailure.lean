prelude
import HallNine

namespace MO515077.HallNine

theorem no_inward_matching (f : Mat → Mat)
    (valid : ∀ x, At x 9 → At (f x) 8 ∧ f x ∈ nbr x) :
    ¬ (∀ x y, At x 9 → At y 9 → f x = f y → x = y) := by
  intro inj
  have e₁ := neighbors_at_eight (Or.inl (rfl : x₁=x₁))
    (valid x₁ exact_x₁).2 (valid x₁ exact_x₁).1.1
  have e₂ := neighbors_at_eight (Or.inr (Or.inl (rfl : x₂=x₂)))
    (valid x₂ exact_x₂).2 (valid x₂ exact_x₂).1.1
  have e₃ := neighbors_at_eight (Or.inr (Or.inr (rfl : x₃=x₃)))
    (valid x₃ exact_x₃).2 (valid x₃ exact_x₃).1.1
  rcases e₁ with a|a <;> rcases e₂ with b|b <;> rcases e₃ with c|c <;>
    first | exact distinct_upper.1 (inj _ _ exact_x₁ exact_x₂ (a.trans b.symm)) |
            exact distinct_upper.2.1 (inj _ _ exact_x₁ exact_x₃ (a.trans c.symm)) |
            exact distinct_upper.2.2 (inj _ _ exact_x₂ exact_x₃ (b.trans c.symm))

#print axioms no_inward_matching

end MO515077.HallNine
