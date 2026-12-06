import Mathlib

namespace Fleet661

/-- The complementary-pair support-template sum bound. -/
theorem support_template_weight_sum_bound
    (t H L M a b k : ℝ) (hHL : L ≤ H) (ha : a ≤ 1) (hb : 0 ≤ b) :
    (t+a*H+b*L+k*M)+(t+(1-b)*H+(1-a)*L+(4-k)*M)
      ≤ 2*(t+H+2*M) := by
  have h := mul_nonneg (sub_nonneg.mpr hHL) (show 0 ≤ 1-a+b by linarith)
  nlinarith only [h]

/-- Product-density bound from a sum bound. -/
theorem support_template_weight_product_bound
    (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hs : u+v ≤ 2*w) : u*v ≤ w^2 := by
  have h := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 2*w+(u+v) by linarith)
  nlinarith only [h, sq_nonneg (u-v)]

end Fleet661
