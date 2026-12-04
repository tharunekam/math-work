import Mathlib

/-!
# Three-cell metric coefficient in a projective grid

For the outer row of the nineteen-cell stress, the weights are (1,-2,1).
The projective denominator and the homogeneous tangent coordinate are affine
in the cell index. The weighted tangent second moment therefore cannot vanish
when the three points are distinct and the denominator is nonzero.
This verifies an algebraic ingredient only, not the unrestricted conjecture.
-/

namespace GridMetricSecondDifference

theorem affine_fraction_difference (a b d e : ℝ)
    (hd : d ≠ 0) (hd1 : d + e ≠ 0) :
    (a + b) / (d + e) - a / d = (b * d - a * e) / (d * (d + e)) := by
  field_simp [hd, hd1] <;> ring

theorem three_cell_second_difference (a b d e : ℝ)
    (hd : d ≠ 0) (hd1 : d + e ≠ 0) (hd2 : d + 2 * e ≠ 0) :
    a ^ 2 / d - 2 * (a + b) ^ 2 / (d + e) + (a + 2 * b) ^ 2 / (d + 2 * e) =
      2 * (b * d - a * e) ^ 2 / (d * (d + e) * (d + 2 * e)) := by
  field_simp [hd, hd1, hd2] <;> ring

theorem three_cell_second_difference_ne (a b d e : ℝ)
    (hd : d ≠ 0) (hd1 : d + e ≠ 0) (hd2 : d + 2 * e ≠ 0)
    (h : (a + b) / (d + e) ≠ a / d) :
    a ^ 2 / d - 2 * (a + b) ^ 2 / (d + e) + (a + 2 * b) ^ 2 / (d + 2 * e) ≠ 0 := by
  have hab : b * d - a * e ≠ 0 := by
    intro hz
    apply h
    apply sub_eq_zero.mp
    rw [affine_fraction_difference a b d e hd hd1, hz, zero_div]
  rw [three_cell_second_difference a b d e hd hd1 hd2]
  exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hab))
    (mul_ne_zero (mul_ne_zero hd hd1) hd2)

end GridMetricSecondDifference

#print axioms GridMetricSecondDifference.affine_fraction_difference
#print axioms GridMetricSecondDifference.three_cell_second_difference
#print axioms GridMetricSecondDifference.three_cell_second_difference_ne
