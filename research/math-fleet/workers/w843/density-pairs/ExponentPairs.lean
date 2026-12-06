import Mathlib

/-! Two complementary exponent pairs give a uniform dyadic estimate on the critical line. -/

namespace Fleet687.ExponentPairs

/-- The normalized main term from the pair (11/82, 57/82) below the square-root scale. -/
theorem small_scale {t p : ℝ} (ht : 0 < t) (hp : 0 ≤ p)
    (h : p ≤ t^((1 : ℝ)/2)) :
    t^((11 : ℝ)/82) * p^((5 : ℝ)/82) ≤ t^((27 : ℝ)/164) := by
  calc
    _ ≤ t^((11 : ℝ)/82) * (t^((1 : ℝ)/2))^((5 : ℝ)/82) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp h (by norm_num)) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht]
      norm_num

/-- The B-transformed pair (8/41, 26/41) supplies the complementary estimate. -/
theorem large_scale {t p : ℝ} (ht : 0 < t) (h : t^((1 : ℝ)/2) ≤ p) :
    t^((8 : ℝ)/41) * p^(-(5 : ℝ)/82) ≤ t^((27 : ℝ)/164) := by
  calc
    _ ≤ t^((8 : ℝ)/41) * (t^((1 : ℝ)/2))^(-(5 : ℝ)/82) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos ht _) h (by norm_num)) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht]
      norm_num

/-- The inverse-frequency error is uniformly bounded over the full Euler–Maclaurin truncation. -/
theorem inverse_frequency {t p : ℝ} (ht : 0 < t) (upper : p ≤ 2*t^2) :
    Real.sqrt p / t ≤ 2 := by
  apply (div_le_iff₀ ht).2
  calc
    Real.sqrt p ≤ Real.sqrt ((2*t)^2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
    _ = 2*t := Real.sqrt_sq (by positivity)

/-- Combine the actual two analytic majorants, including their separate constants and errors. -/
theorem dyadic_bound {t p S c₁ c₂ : ℝ} (ht : 1 ≤ t) (hp : 0 ≤ p)
    (range : p ≤ 2*t^2) (c₁pos : 0 ≤ c₁) (c₂pos : 0 ≤ c₂)
    (first : S ≤ c₁ * (t^((11 : ℝ)/82) * p^((5 : ℝ)/82) + Real.sqrt p/t))
    (dual : S ≤ c₂ * (t^((8 : ℝ)/41) * p^(-(5 : ℝ)/82) + Real.sqrt p/t)) :
    S ≤ 3 * max c₁ c₂ * t^((27 : ℝ)/164) := by
  have tpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have unit : 1 ≤ t^((27 : ℝ)/164) := Real.one_le_rpow ht (by norm_num)
  have tail : Real.sqrt p/t ≤ 2 := inverse_frequency tpos range
  have close (c m : ℝ) (nonneg : 0 ≤ c) (major : S ≤ c*(m + Real.sqrt p/t))
      (bound : m ≤ t^((27 : ℝ)/164)) (constant : c ≤ max c₁ c₂) :
      S ≤ 3 * max c₁ c₂ * t^((27 : ℝ)/164) := by
    calc
      S ≤ c*(m + Real.sqrt p/t) := major
      _ ≤ c*(3*t^((27 : ℝ)/164)) := mul_le_mul_of_nonneg_left (by linarith) nonneg
      _ ≤ max c₁ c₂ * (3*t^((27 : ℝ)/164)) :=
        mul_le_mul_of_nonneg_right constant (by positivity)
      _ = _ := by ring
  rcases le_total p (t^((1 : ℝ)/2)) with lower | upper
  · exact close _ _ c₁pos first (small_scale tpos hp lower) (le_max_left _ _)
  · exact close _ _ c₂pos dual (large_scale tpos upper) (le_max_right _ _)

/-- The classical loss can be absorbed below one sixth, preserving positive five-eighths slack. -/
theorem registered_exponent_slack :
    (27 : ℝ)/164 + 3/8200 = 33/200 ∧
    2*(1 + 2*((33 : ℝ)/200)) = 133/50 ∧
    1 - ((133 : ℝ)/50)*(1-5/8) = 1/400 := by norm_num

#print axioms small_scale
#print axioms large_scale
#print axioms inverse_frequency
#print axioms dyadic_bound
#print axioms registered_exponent_slack

end Fleet687.ExponentPairs
