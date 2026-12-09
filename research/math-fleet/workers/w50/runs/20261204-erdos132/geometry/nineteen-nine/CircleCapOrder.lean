import Mathlib

namespace Erdos132.CircleCapOrder

/-- In the unit disk cap beyond a chord, one endpoint is the unique farthest
point from the other endpoint. -/
theorem cap_farthest_endpoint {c s v w : ℝ}
    (c_positive : 0 < c) (s_positive : 0 < s)
    (unit_circle : c^2+s^2 = 1)
    (in_cap : c ≤ v) (in_disk : v^2+w^2 ≤ 1)
    (farther : 4*s^2 ≤ (v-c)^2+(w-s)^2) : v = c ∧ w = -s := by
  have v_square := mul_nonneg (sub_nonneg.mpr in_cap)
    (show 0 ≤ v+c by linarith)
  have w_bound : -s ≤ w := by
    by_contra! contrary
    have product := mul_pos (show 0 < -w-s by linarith)
      (show 0 < s-w by linarith)
    nlinarith only [v_square, unit_circle, in_disk, product]
  have first := mul_nonneg c_positive.le (sub_nonneg.mpr in_cap)
  have second := mul_nonneg s_positive.le (show 0 ≤ w+s by linarith)
  have first_zero : c*(v-c) = 0 := by
    nlinarith only [unit_circle, in_disk, farther, first, second]
  have second_zero : s*(w+s) = 0 := by
    nlinarith only [unit_circle, in_disk, farther, first, second]
  have vx := (mul_eq_zero.mp first_zero).resolve_left (ne_of_gt c_positive)
  have wy := (mul_eq_zero.mp second_zero).resolve_left (ne_of_gt s_positive)
  exact ⟨by linarith, by linarith⟩

/-- Two equally long spokes to a point in the short unit-disk cap cannot
coexist with a short spoke to the other chord endpoint. -/
theorem long_pair_short_third_impossible {c s p q v w : ℝ}
    (s_positive : 0 < s) (short_arc : s ≤ c)
    (unit_circle : c^2+s^2 = 1) (strict_cap : 0 < p)
    (in_disk : (c+p)^2+(s-q)^2 ≤ 1)
    (equal_spokes : (v-c)^2+(w-s)^2 = (v-c-p)^2+(w-s+q)^2)
    (long_spoke : 1 < (v-c)^2+(w-s)^2)
    (short_spoke : (v-c)^2+(w+s)^2 ≤ 1) : False := by
  have c_positive : 0 < c := lt_of_lt_of_le s_positive short_arc
  have q_positive : 0 < q := by
    by_contra! contrary
    have left_product := mul_pos c_positive strict_cap
    have right_product := mul_nonpos_of_nonneg_of_nonpos s_positive.le contrary
    nlinarith only [unit_circle, in_disk, left_product, right_product,
      sq_nonneg p, sq_nonneg q]
  have p_le_q : p ≤ q := by
    by_contra! contrary
    have first := mul_nonneg (sub_nonneg.mpr short_arc) strict_cap.le
    have second := mul_pos s_positive (sub_pos.mpr contrary)
    nlinarith only [unit_circle, in_disk, first, second, sq_nonneg p, sq_nonneg q]
  have w_negative : w < 0 := by
    by_contra! contrary
    have product := mul_nonneg s_positive.le contrary
    nlinarith only [long_spoke, short_spoke, product]
  have v_negative : v < 0 := by
    by_contra! contrary
    have first := mul_nonneg contrary strict_cap.le
    have second := mul_neg_of_neg_of_pos w_negative q_positive
    nlinarith only [unit_circle, in_disk, equal_spokes, first, second]
  have v_le_w : v ≤ w := by
    by_contra! contrary
    have first := mul_nonneg (sub_nonneg.mpr p_le_q) (neg_nonneg.mpr v_negative.le)
    have second := mul_pos (sub_pos.mpr contrary) q_positive
    nlinarith only [unit_circle, in_disk, equal_spokes, first, second]
  have first := mul_nonneg (sub_nonneg.mpr short_arc) (neg_nonneg.mpr v_negative.le)
  have second := mul_nonneg s_positive.le (sub_nonneg.mpr v_le_w)
  have strict_square := mul_pos (neg_pos.mpr w_negative) (neg_pos.mpr w_negative)
  nlinarith only [unit_circle, short_spoke, first, second, strict_square, sq_nonneg v]

end Erdos132.CircleCapOrder

#print axioms Erdos132.CircleCapOrder.cap_farthest_endpoint
#print axioms Erdos132.CircleCapOrder.long_pair_short_third_impossible
