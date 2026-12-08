import Mathlib

namespace FleetHelpers.PrefixSurplus

theorem retained_tangent (x λ₀ : ℝ) : λ₀ * x - λ₀ ^ 2 / 2 ≤ x ^ 2 / 2 := by
  nlinarith [sq_nonneg (x - λ₀)]

theorem source_gain_value (v K : ℝ) (hK : 0 < K) :
    (v / K) * v - K * (v / K) ^ 2 / 2 = v ^ 2 / (2 * K) := by
  field_simp [ne_of_gt hK]
  <;> ring

theorem source_gain_optimal (v K λ₀ : ℝ) (hK : 0 < K) :
    λ₀ * v - K * λ₀ ^ 2 / 2 ≤ v ^ 2 / (2 * K) := by
  apply (le_div_iff₀ (by positivity : 0 < 2 * K)).2
  nlinarith [sq_nonneg (v - K * λ₀)]

theorem minimum_sources (U C : ℝ) (hU : 0 ≤ U) (hC : 0 ≤ C) (h : 1 ≤ U + C) :
    min 1 C - max 0 (1 - U) = min (min 1 (U + C - 1)) (min U C) := by
  rcases le_total U 1 with h₁ | h₁ <;> rcases le_total C 1 with h₂ | h₂ <;>
    simp only [min_def, max_def] <;> split_ifs <;> linarith

end FleetHelpers.PrefixSurplus
