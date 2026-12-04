import Mathlib

/-!
# Three-point stress moment in an arbitrary nondegenerate grid

The outer support has three incident cells. Vanishing zeroth and first
moments and a nonzero weight at one of the cells imply a nonzero second
moment, independently of the other two weights and of the Euclidean chart.
This is an algebraic ingredient of the metric obstruction, not the root.
-/

namespace GridMetricMoment

theorem second_moment_factor (a b c x y z : ℝ)
    (h0 : a + b + c = 0) (h1 : a * x + b * y + c * z = 0) :
    a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = c * (z - x) * (z - y) := by
  linear_combination (x + y) * h1 - x * y * h0

theorem second_moment_ne (a b c x y z : ℝ)
    (h0 : a + b + c = 0) (h1 : a * x + b * y + c * z = 0)
    (hc : c ≠ 0) (hzx : z ≠ x) (hzy : z ≠ y) :
    a * x ^ 2 + b * y ^ 2 + c * z ^ 2 ≠ 0 := by
  rw [second_moment_factor a b c x y z h0 h1]
  exact mul_ne_zero (mul_ne_zero hc (sub_ne_zero.mpr hzx)) (sub_ne_zero.mpr hzy)

end GridMetricMoment

#print axioms GridMetricMoment.second_moment_factor
#print axioms GridMetricMoment.second_moment_ne
