import Mathlib

namespace FleetHelpers.SingletonPricing

theorem pair_numerator (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hX : x ≤ 3/4) (hY : y ≤ 3/4) (hp : x*y ≤ 1/4) :
    9*x+9*y-11*x*y ≤ 7 := by
  by_cases h : x ≤ 1/3
  · have p := mul_nonneg (show 0 ≤ 1/3-x by linarith) (show 0 ≤ 9-11*y by linarith)
    nlinarith
  · have q := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x-1/3 by linarith)
      (show x-3/4 ≤ 0 by linarith)
    have p := mul_nonneg (show 0 ≤ 9-11*x by linarith) (show 0 ≤ 1/4-x*y by linarith)
    by_contra hf
    have bad := mul_pos (show 0 < x by linarith) (show 0 < 9*x+9*y-11*x*y-7 by linarith)
    nlinarith

theorem per_row (x : ℝ) (hx : x < 1) :
    x + (1-2/(11*(1-x)))*(1-x) = 9/11 := by
  have h : 1-x ≠ 0 := by linarith
  field_simp [h] <;> ring

theorem exceptional_capacity (k b : ℝ) (h : b ≤ 1+(k-1)*(9/11)) :
    b ≤ (9*k+2)/11 := by linarith

end FleetHelpers.SingletonPricing
