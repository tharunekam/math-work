import Mathlib

namespace FleetHelpers.BoundedOutgoing

theorem square_tangent (x : ℝ) : 4*x-1 ≤ 4*x^2 := by
  nlinarith only [sq_nonneg (2*x-1)]

theorem small_part_polynomial {a : ℝ} (h : 1 ≤ a) (h' : a ≤ 4/3) :
    1 ≤ 12*a^3-40*a^2+49*a-20 := by
  have hs : 0 ≤ a-1 := by linarith
  have ht : 0 ≤ 5-4*(a-1) := by linarith
  nlinarith only [mul_nonneg hs ht, pow_nonneg hs 3]

theorem asymmetric_part_cap {a : ℝ} (h : 1/2 ≤ a) (h' : a ≤ 8/9) :
    (256:ℝ)/729 ≤ 4*a^2*(1-a) := by
  have ha : 0 ≤ a := by linarith
  have hq : 0 ≤ 4*a^2-4*a/9-32/81 := by
    nlinarith only [mul_nonneg ha (show 0 ≤ a-1/2 by linarith), h]
  nlinarith only [mul_nonneg (show 0 ≤ 8/9-a by linarith) hq]

theorem asymmetric_variance {a l : ℝ} :
    4*a^2*(1-a)*l ≤ ((1-a)*l+a^2)^2 := by
  nlinarith only [sq_nonneg ((1-a)*l-a^2)]

theorem small_mass_square {x y : ℝ} (hy : 0 ≤ y) (hxy : 2*x+y ≤ 1) :
    (x+y)^2 ≤ x^2+y := by
  nlinarith only [mul_nonneg hy (show 0 ≤ 1-2*x-y by linarith)]

theorem stationary_square {z : ℝ} (hz : z ≤ 1/2) :
    (5:ℝ)/4 ≤ 4*(1-z)^2+z^2 := by
  nlinarith only [mul_nonneg (show 0 ≤ 1/2-z by linarith)
      (show 0 ≤ 11/2-5*z by linarith)]

theorem stationary_linear {z : ℝ} (hz : z ≤ 1/2) :
    (5:ℝ)/4 ≤ 4*(1-z)^2+z/2 := by
  nlinarith only [mul_nonneg (show 0 ≤ 1/2-z by linarith)
      (show 0 ≤ 11/2-4*z by linarith)]

theorem outgoing_gain_upper {a : ℝ} (lo : 15/8 ≤ a) (hi : a ≤ 5/2) :
    a/2 ≤ 4*(a-1)-(2*a-15/4)*a := by
  have ht := mul_nonneg (show 0 ≤ 5/2-a by linarith)
    (show 0 ≤ 2*a-9/4 by linarith)
  nlinarith only [ht, lo]

end FleetHelpers.BoundedOutgoing
