import Mathlib

namespace Erdos132.CommonMateGap

/-- A circle chord of length at most its radius gives this rational height bound. -/
theorem height_bound {L s h : ℝ}
    (radius_positive : 0 < L) (chord_nonnegative : 0 ≤ s)
    (chord_bound : s ≤ L) (height_positive : 0 < h)
    (circle : 4*h^2+s^2 = 4*L^2) : 6*L < 7*h := by
  have chord_square : s^2 ≤ L^2 := by
    have product := mul_nonneg (sub_nonneg.mpr chord_bound)
      (show 0 ≤ L+s by linarith)
    nlinarith only [product]
  have radius_square := mul_pos radius_positive radius_positive
  by_contra! contrary
  have product := mul_nonneg (show 0 ≤ 6*L-7*h by linarith)
    (show 0 ≤ 6*L+7*h by linarith)
  nlinarith only [circle, chord_square, radius_square, product]

/-- A distance bounded by the separation of the two same-side circle centers
is controlled by the gap between their radii. -/
theorem ordinary_gap {D L s h k d : ℝ}
    (radius_positive : 0 < L) (radius_order : L < D)
    (chord_nonnegative : 0 ≤ s) (chord_bound : s ≤ L)
    (height_positive : 0 < h) (outer_height_positive : 0 < k)
    (unit_circle : 4*h^2+s^2 = 4*L^2)
    (diameter_circle : 4*k^2+s^2 = 4*D^2)
    (distance_bound : d ≤ k-h) : 6*d < 7*(D-L) := by
  have inner := height_bound radius_positive chord_nonnegative chord_bound
    height_positive unit_circle
  have outer := height_bound (lt_trans radius_positive radius_order)
    chord_nonnegative (le_trans chord_bound radius_order.le)
    outer_height_positive diameter_circle
  have factor : (k-h)*(k+h) = (D-L)*(D+L) := by
    nlinarith only [unit_circle, diameter_circle]
  have sum_bound : 6*(D+L) < 7*(k+h) := by linarith only [inner, outer]
  have product := mul_pos (sub_pos.mpr radius_order) (sub_pos.mpr sum_bound)
  have center_bound : 6*(k-h) < 7*(D-L) := by
    by_contra! contrary
    have opposite := mul_nonneg (show 0 ≤ 6*(k-h)-7*(D-L) by linarith)
      (show 0 ≤ k+h by linarith)
    nlinarith only [factor, product, opposite]
  linarith only [distance_bound, center_bound]

/-- Three independent diameter directions give a stronger squared-gap estimate. -/
theorem squared_gap {D L s h k d : ℝ}
    (radius_positive : 0 < L) (chord_nonnegative : 0 ≤ s)
    (chord_bound : s ≤ L) (height_positive : 0 < h)
    (height_order : h < k)
    (unit_circle : 4*h^2+s^2 = 4*L^2)
    (diameter_circle : 4*k^2+s^2 = 4*D^2)
    (diameter_bound : 3*D^2 ≤ 4*L^2)
    (distance_nonnegative : 0 ≤ d) (distance_bound : d ≤ k-h) :
    109*d^2 < 10*(D^2-L^2) := by
  have chord_square : s^2 ≤ L^2 := by
    have product := mul_nonneg (sub_nonneg.mpr chord_bound)
      (show 0 ≤ L+s by linarith)
    nlinarith only [product]
  have height_ratio : 9*k^2 ≤ 13*h^2 := by
    nlinarith only [unit_circle, diameter_circle, diameter_bound, chord_square]
  have height_square := mul_pos height_positive height_positive
  have ratio : 99*k < 119*h := by
    by_contra! contrary
    have product := mul_nonneg (show 0 ≤ 99*k-119*h by linarith)
      (show 0 ≤ 99*k+119*h by linarith)
    nlinarith only [height_ratio, height_square, product]
  have strict_product := mul_pos (sub_pos.mpr height_order)
    (show 0 < 119*h-99*k by linarith)
  have distance_product := mul_nonneg (show 0 ≤ k-h-d by linarith)
    (show 0 ≤ k-h+d by linarith)
  nlinarith only [unit_circle, diameter_circle, strict_product, distance_product]

end Erdos132.CommonMateGap

#print axioms Erdos132.CommonMateGap.height_bound
#print axioms Erdos132.CommonMateGap.ordinary_gap
#print axioms Erdos132.CommonMateGap.squared_gap
