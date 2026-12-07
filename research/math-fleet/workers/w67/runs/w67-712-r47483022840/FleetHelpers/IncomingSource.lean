import Mathlib

namespace FleetHelpers.IncomingSource

theorem capped_cost (a c p q k m : ℝ) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hk : 0 ≤ k) (hm : 0 ≤ m) :
    a * q * min m (k * p) - c * p * m ≤
      k * p * max (a * q - c * p) 0 := by
  let z := min m (k * p)
  have hz : 0 ≤ z := le_min hm (mul_nonneg hk hp)
  have hzm : z ≤ m := min_le_left _ _
  have hzp : z ≤ k * p := min_le_right _ _
  have hcost := mul_le_mul_of_nonneg_left hzm (mul_nonneg hc hp)
  change a * q * z - c * p * m ≤ _
  calc
    _ ≤ (a * q - c * p) * z := by nlinarith
    _ ≤ max (a * q - c * p) 0 * z :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hz
    _ ≤ max (a * q - c * p) 0 * (k * p) :=
      mul_le_mul_of_nonneg_left hzp (le_max_right _ _)
    _ = _ := mul_comm _ _

theorem marginal_square (p m z k : ℝ) (hz : 0 ≤ z) (hm : z ≤ m)
    (hp : z ≤ k * p) : z ^ 2 ≤ k * p * m := by
  have h := mul_le_mul hp hm hz (le_trans hz hp)
  nlinarith

theorem optimal_cap (a c k q z : ℝ) (hc : 0 < c) (hk : 0 < k) :
    a*q*z - (c/k)*z^2 =
      k*a^2*q^2/(4*c) - (c/k)*(z-k*a*q/(2*c))^2 := by
  field_simp [ne_of_gt hc, ne_of_gt hk] <;> ring

theorem incoming_factor (q : ℝ) (hl : 0 ≤ q) (hu : q ≤ 1) :
    2*q^2 - q^3 ≤ 1 := by
  have h := mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ 1 + q - q^2 by nlinarith [mul_nonneg hl (sub_nonneg.mpr hu)])
  nlinarith

theorem maximum_row_deficit (R u : ℝ) (hR : 1 ≤ R) (hu : 0 ≤ u)
    (hmax : u ≤ R) : R * max (1-u) 0 ≤ R-u := by
  by_cases h : 0 ≤ 1-u
  · rw [max_eq_left h]
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) hu]
  · rw [max_eq_right (le_of_not_ge h)]
    nlinarith

end FleetHelpers.IncomingSource
