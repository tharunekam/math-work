import Init

namespace IndependentGaussian

private theorem square_nonneg (a : Int) : 0 ≤ a ^ 2 := by
  by_cases h : 0 ≤ a
  · have := Int.mul_nonneg h h
    grind
  · have := Int.mul_nonneg (show 0 ≤ -a by omega) (show 0 ≤ -a by omega)
    grind

theorem four_points (a b : Int) (h : a ^ 2 + b ^ 2 = 1) :
    (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
  have := square_nonneg (a - 1)
  have := square_nonneg (a + 1)
  have := square_nonneg (b - 1)
  have := square_nonneg (b + 1)
  have := square_nonneg a
  have := square_nonneg b
  have aa : a = -1 ∨ a = 0 ∨ a = 1 := by grind
  have bb : b = -1 ∨ b = 0 ∨ b = 1 := by grind
  grind

theorem converse (a b : Int) :
    ((a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1)) →
    a ^ 2 + b ^ 2 = 1 := by grind

#print axioms four_points
#print axioms converse

end IndependentGaussian
