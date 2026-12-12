import Mathlib

namespace W57.OrderedIntervals

/-- A private chord of the earlier interval has strictly negative linear row. -/
theorem private_left (x h a b : ℝ) (hx : 0 < x) (hh : h < b) (hab : b ≤ a) :
    x * (h - a) < 0 :=
  mul_neg_of_pos_of_neg hx (sub_neg.mpr (lt_of_lt_of_le hh hab))

/-- A private chord of the later interval has strictly negative linear row. -/
theorem private_right (x h a b : ℝ) (hx : 0 < x) (hh : a < h) (hab : b ≤ a) :
    -(x * (h - b)) < 0 :=
  neg_neg_of_pos (mul_pos hx (sub_pos.mpr (lt_of_le_of_lt hab hh)))

/-- Shared chord projection reduces exactly to the difference of slopes. -/
theorem shared_row (x h a b : ℝ) :
    x * (h - a) - x * (h - b) = x * (b - a) := by ring

theorem shared_strict (x h a b : ℝ) (hx : 0 < x) (hab : b < a) :
    x * (h - a) - x * (h - b) < 0 := by
  rw [shared_row]
  exact mul_neg_of_pos_of_neg hx (sub_neg.mpr hab)

theorem equal_slope_quadratic (t x : ℝ) (ht : 0 < t) (hsmall : t^2 / 4 < x) :
    -t^2*x+t^4/4 < 0 := by
  have hp : 0 < t^2 * (x - t^2/4) :=
    mul_pos (by positivity) (sub_pos.mpr hsmall)
  nlinarith

theorem contact_quadratic_lower (a u : ℝ) (hu : u ≤ 1) :
    (1:ℝ)/2 ≤ 1+a^2-u/2 := by nlinarith [sq_nonneg a]

end W57.OrderedIntervals
