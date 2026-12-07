import Mathlib.Tactic.Linarith

namespace W9061577.ZeroSum

theorem omitted_value (z : ℤ) : z^3 - z ≠ 210768 := by
  intro eqn
  by_cases h : z ≤ 59
  · have q : 0 ≤ z^2 + 59*z + 3480 := by nlinarith [sq_nonneg (2*z+59)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) q]
  · have hz : 60 ≤ z := by omega
    have q : 0 ≤ z^2 + 60*z + 3599 := by nlinarith [sq_nonneg (2*z+60)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) q]

theorem zero_pair (x y z : ℤ) (hz : x+y=0) :
    x^3-x + (y^3-y) + (z^3-z) ≠ 210768 := by
  have hy : y = -x := by omega
  rw [hy]
  intro bad
  apply omitted_value z
  nlinarith [bad]

end W9061577.ZeroSum
