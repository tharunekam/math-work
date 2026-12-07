import Mathlib

namespace FleetHelpers.BilateralSource

theorem cap_product {m p : ℝ} (hm : 0 ≤ m) (hp : 0 ≤ p) :
    (min m (p/2))^2 ≤ p*m/2 := by
  by_cases h : m ≤ p/2
  · rw [min_eq_left h]
    nlinarith only [mul_nonneg hm (sub_nonneg.mpr h)]
  · have hh : p/2 ≤ m := le_of_lt (lt_of_not_ge h)
    rw [min_eq_right hh]
    nlinarith only [mul_nonneg hp (sub_nonneg.mpr hh)]

theorem two_part_cauchy {a b x y : ℝ} :
    (a*x+b*y)^2 ≤ (a^2+b^2)*(x^2+y^2) := by
  nlinarith only [sq_nonneg (a*y-b*x)]

theorem eliminate_square {S H A c z : ℝ} (hA : 0 < A)
    (h : H+A*z^2-c*z ≤ S) : H-c^2/(4*A) ≤ S := by
  have hgap : H-S ≤ c^2/(4*A) := by
    apply (le_div_iff₀ (show 0 < 4*A by positivity)).2
    nlinarith only [mul_nonneg (show 0 ≤ 4*A by positivity) (sub_nonneg.mpr h),
      sq_nonneg (2*A*z-c)]
  linarith

noncomputable def lower (K P N : ℝ) : ℝ :=
  K/2-K^2/36-K^2*N/(32*(P-K/2))

theorem six_sources_eight : lower 4 8 6 = 19/18 := by norm_num [lower]
theorem six_small_eight : 1 < lower (31/10) 8 6 := by norm_num [lower]
theorem six_sources_sharp_price : lower 4 (37/5) 6 = 1 := by norm_num [lower]

end FleetHelpers.BilateralSource
