import Mathlib

namespace FleetHelpers.OrthogonalPrefix

theorem orthogonal_split (x A v W : ℝ) (hx : 0 < x) (hA : x < A) :
    v ^ 2 / x + (W - v) ^ 2 / (A - x) =
      W ^ 2 / A + (1 / x + 1 / (A - x)) * (v - x / A * W) ^ 2 := by
  have hpos : 0 < A := lt_trans hx hA
  have htail : A - x ≠ 0 := ne_of_gt (sub_pos.mpr hA)
  field_simp [ne_of_gt hx, ne_of_gt hpos, htail]
  <;> ring

theorem two_moment_cauchy (x y c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    (x + y) ^ 2 / (c + d) ≤ x ^ 2 / c + y ^ 2 / d := by
  have hsum : 0 < c + d := add_pos hc hd
  apply (div_le_iff₀ hsum).2
  apply le_of_sub_nonneg
  have h : 0 ≤ (d*x - c*y)^2 / (c*d) := div_nonneg (sq_nonneg _) (mul_pos hc hd).le
  convert h using 1 <;> field_simp [ne_of_gt hc, ne_of_gt hd] <;> ring

theorem interval_affine_variation (u v : ℝ) :
    (v ^ 3 - u ^ 3) / 3 - (v - u) * ((u + v) / 2) ^ 2 =
      (v - u) ^ 3 / 12 := by ring

theorem moment_projection (z t target C : ℝ) (hC : 0 < C) :
    t * (1 / 2 - z) + (z - target) ^ 2 / C =
      (z - (target + t*C/2)) ^ 2 / C +
      t * (1/2 - target) - t^2*C/4 := by
  field_simp [ne_of_gt hC] <;> ring

end FleetHelpers.OrthogonalPrefix
