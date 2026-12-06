import Mathlib

namespace Fleet661

/-- Complementary binary labels agree in exactly one designated slot. -/
theorem complementary_slot_exact_one (a b : Bool) :
    (a = b ∧ a ≠ !b) ∨ (a ≠ b ∧ a = !b) := by
  cases a <;> cases b <;> decide

/-- Two integer difference labels recover both original labels. -/
theorem complementary_slot_integer_syndrome_injective
    (a b c d : ℤ) (h₁ : a-b = c-d) (h₂ : a+b-1 = c+d-1) :
    a = c ∧ b = d := by
  constructor <;> omega

end Fleet661
