import Mathlib

namespace W842OccupancyUnrestricted

/-- Algebraic core of the scaled symmetric-integrand comparison. -/
theorem pair_scaled_compare (u v d : ℝ) (hu : 0 < u) (huv : u ≤ v)
    (hd : d ^ 2 < u ^ 2) :
    v ^ 2 / (v ^ 2 - d ^ 2) ≤ u ^ 2 / (u ^ 2 - d ^ 2) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hsq : u ^ 2 ≤ v ^ 2 := by
    have h := mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ v + u by linarith)
    nlinarith only [h]
  have hdv : 0 < v ^ 2 - d ^ 2 := sub_pos.mpr (lt_of_lt_of_le hd hsq)
  apply (div_le_div_iff₀ hdv (sub_pos.mpr hd)).2
  apply sub_nonneg.mp
  calc
    0 ≤ (v ^ 2 - u ^ 2) * d ^ 2 := mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg d)
    _ = u ^ 2 * (v ^ 2 - d ^ 2) - v ^ 2 * (u ^ 2 - d ^ 2) := by ring

/-- Algebraic core of the scaled shifted-integrand comparison. -/
theorem shifted_scaled_compare (u v a : ℝ) (hu : 0 < u) (huv : u < v)
    (ha : 0 < a) : u / (u + a) < v / (v + a) := by
  have h1 : 0 < u + a := add_pos hu ha
  have h2 : 0 < v + a := add_pos (lt_trans hu huv) ha
  apply (div_lt_div_iff₀ h1 h2).2
  apply sub_pos.mp
  calc
    0 < (v - u) * a := mul_pos (sub_pos.mpr huv) ha
    _ = v * (u + a) - u * (v + a) := by ring

end W842OccupancyUnrestricted
