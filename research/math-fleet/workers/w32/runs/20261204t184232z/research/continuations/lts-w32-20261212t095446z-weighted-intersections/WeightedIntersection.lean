import Mathlib

namespace Fleet661WeightedIntersection

theorem three_indicator_bound (a b c : Bool) :
    (if a then 1 else 0 : ℕ) + (if b then 1 else 0) + (if c then 1 else 0) ≤
    1 + (if a && b then 1 else 0) + (if a && c then 1 else 0) +
      (if b && c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

theorem triple_exclusion (P B x y z : ℝ)
    (hB : 0 ≤ B) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxB : x ≤ B) (hyB : y ≤ B) (hzB : z ≤ B)
    (hprod : P ≤ (x*y*z)^2) : P ≤ B^6 := by
  have hxy : x*y ≤ B*B := mul_le_mul hxB hyB hy hB
  have hxyz : x*y*z ≤ B*B*B :=
    mul_le_mul hxy hzB hz (mul_nonneg hB hB)
  have hnn : 0 ≤ x*y*z := mul_nonneg (mul_nonneg hx hy) hz
  have hsq : (x*y*z)*(x*y*z) ≤ (B*B*B)*(B*B*B) :=
    mul_le_mul hxyz hxyz hnn (by positivity)
  nlinarith

theorem weighted_capacity (m W L : ℝ)
    (h : 4*L < W) (hm : m > 0)
    (hc : m*m*W/4 ≤ m*W + m*(m-1)*L) :
    m ≤ (W-L)/(W/4-L) := by
  apply (le_div_iff₀ (by linarith : 0 < W/4-L)).2
  by_contra! hbad
  have hh := mul_pos hm (sub_pos.mpr hbad)
  nlinarith

end Fleet661WeightedIntersection
