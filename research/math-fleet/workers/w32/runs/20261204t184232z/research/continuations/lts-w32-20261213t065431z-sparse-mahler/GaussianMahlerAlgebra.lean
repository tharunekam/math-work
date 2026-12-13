import Mathlib

namespace Fleet661

/-- Scalar endpoint of the Blaschke/Wiener coefficient argument. -/
theorem gaussianMahler_gap_scalar (r : ℝ) (hr : 0 ≤ r)
    (h : r ≤ 2 * (1-r^2)) :
    r ≤ (Real.sqrt 17 - 1)/4 := by
  have hs : (Real.sqrt 17)^2 = 17 := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg (17 : ℝ)
  by_contra! hc
  have h₁ : 0 < 4*r+1-Real.sqrt 17 := by linarith
  have h₂ : 0 < 4*r+1+Real.sqrt 17 := by linarith
  nlinarith [mul_pos h₁ h₂]

theorem gaussianMahler_gap_norm (a b c d : ℤ) :
    (a*c-b*d)^2 + (a*d+b*c)^2 = (a^2+b^2)*(c^2+d^2) := by ring

theorem gaussianMahler_seed_equal :
    (-6270 : ℤ)^2+2932^2 = (-6750 : ℤ)^2+1532^2 := by norm_num

theorem gaussianMahler_seed_normalized :
    (70 : ℤ)*(-93)-(-24)*10 = -6270 ∧
    70*10+(-24)*(-93) = 2932 ∧
    70*(-93)-(-24)*(-10) = -6750 ∧
    70*(-10)+(-24)*(-93) = 1532 := by norm_num

theorem gaussianMahler_two_sign_norm_sum (a b c d : ℤ) :
    ((a+c)^2+(b+d)^2)+((a-c)^2+(b-d)^2) =
      2*(a^2+b^2)+2*(c^2+d^2) := by ring

theorem gaussianMahler_gap_budget (X Y P : ℝ)
    (h₁ : P ≤ X) (h₂ : X ≤ Y) (h₃ : Y < P) : False := by linarith

end Fleet661
