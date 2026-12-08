import Mathlib

namespace W163.RandomOrderCorner

theorem coefficientBound (h : ℝ) (hh : h ≤ 2 ∨ 4 ≤ h) :
    8 * (h - 1) ≤ h * (h + 2) := by
  rcases hh with h2 | h4
  · have h4' : h ≤ 4 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h4')]
  · have h2' : 2 ≤ h := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h2') (sub_nonneg.mpr h4)]

theorem highCoefficientBound (h : ℝ) (hh : 8 ≤ h) :
    80 * (h - 1) ≤ 7 * h * (h + 2) := by
  have hp : 0 ≤ 7 * h - 10 := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) hp]

theorem powerTwoDichotomy (d : ℕ) :
    (2 : ℕ)^d ≤ 2 ∨ 4 ≤ (2 : ℕ)^d := by
  cases d with
  | zero => norm_num
  | succ d =>
    cases d with
    | zero => norm_num
    | succ d =>
      right
      simp only [pow_succ]
      have hp : 0 < (2 : ℕ)^d := by positivity
      omega

theorem normalizedBound (h : ℝ) (hp : 0 < h) (hh : h ≤ 2 ∨ 4 ≤ h) :
    2 * (h - 1) / (h * (h + 2)) ≤ 1 / 4 := by
  have hp' : 0 < h + 2 := by linarith
  apply (div_le_iff₀ (mul_pos hp hp')).2
  nlinarith [coefficientBound h hh]

theorem normalizedHighBound (h : ℝ) (hh : 8 ≤ h) :
    2 * (h - 1) / (h * (h + 2)) ≤ 7 / 40 := by
  have hp : 0 < h := by linarith
  have hp' : 0 < h + 2 := by linarith
  apply (div_le_iff₀ (mul_pos hp hp')).2
  nlinarith [highCoefficientBound h hh]

theorem boundaryValues :
    2 * ((1 : ℝ) - 1) / (1 * (1 + 2)) = 0 ∧
    2 * ((2 : ℝ) - 1) / (2 * (2 + 2)) = 1/4 ∧
    2 * ((4 : ℝ) - 1) / (4 * (4 + 2)) = 1/4 ∧
    2 * ((8 : ℝ) - 1) / (8 * (8 + 2)) = 7/40 := by norm_num

#print axioms coefficientBound
#print axioms highCoefficientBound
#print axioms powerTwoDichotomy
#print axioms normalizedBound
#print axioms normalizedHighBound
#print axioms boundaryValues

end W163.RandomOrderCorner
