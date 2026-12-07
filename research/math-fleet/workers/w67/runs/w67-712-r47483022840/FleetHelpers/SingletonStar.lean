import Mathlib

namespace FleetHelpers.SingletonStar

theorem comparable_middle (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (h : 8*p ≤ 6*Real.sqrt (p*q)) : 16*p ≤ 9*q := by
  have hsq := mul_self_le_mul_self (by positivity : 0 ≤ 8*p) h
  have hroot := Real.sq_sqrt (mul_nonneg hp.le hq)
  by_contra! hbad
  nlinarith [mul_pos hp (sub_pos.mpr hbad)]

theorem residual_price (p q r : ℝ) (hp : 0 < p)
    (h : 8*p*q ≤ 6*p*r) : 4*q ≤ 3*r := by
  by_contra! hbad
  nlinarith [mul_pos hp (sub_pos.mpr hbad)]

theorem box_gain (v u slope cost : ℝ) (hv : 0 ≤ v) (hvu : v ≤ u)
    (hc : 0 ≤ cost) : slope*v-cost ≤ max 0 (slope*u-cost) := by
  by_cases hs : 0 ≤ slope
  · exact (sub_le_sub_right (mul_le_mul_of_nonneg_left hvu hs) cost).trans (le_max_right _ _)
  · apply le_trans _ (le_max_left _ _)
    have h0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) hv
    linarith

theorem shared_price {ι : Type*} (t : Finset ι) (v x y g : ι → ℝ)
    (a b X Y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : (∑ i ∈ t, x i) ≤ X) (hy : (∑ i ∈ t, y i) ≤ Y)
    (hc : ∀ i ∈ t, v i ≤ a*x i + b*y i + g i) :
    (∑ i ∈ t, v i) ≤ a*X + b*Y + (∑ i ∈ t, g i) := by
  calc
    (∑ i ∈ t, v i) ≤ ∑ i ∈ t, (a*x i + b*y i + g i) := Finset.sum_le_sum hc
    _ = a*(∑ i ∈ t, x i) + b*(∑ i ∈ t, y i) + (∑ i ∈ t, g i) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := add_le_add_right
      (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)) _

end FleetHelpers.SingletonStar
