import Mathlib

namespace Fleet661

/-- Clearing the localized squared-difference budget without an origin radius. -/
theorem localized_difference_budget (q e f g k m D2 : ℝ)
    (hq : q = e * f * g) (hf : 0 ≤ f)
    (h : (g * k)^2 * (e * m) ≤ D2) :
    q * g * k^2 * m ≤ f * D2 := by
  calc
    q * g * k^2 * m = f * ((g * k)^2 * (e * m)) := by rw [hq]; ring
    _ ≤ f * D2 := mul_le_mul_of_nonneg_left h hf

/-- The diameter-localized energy inequality transfers to a local cluster. -/
theorem localized_cluster_quadratic (s K M : ℝ)
    (hs : 0 ≤ s) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (h : s^2 ≤ K * (s + M)) :
    s ≤ K + Real.sqrt (K * M) := by
  have hm : 0 ≤ K * M := mul_nonneg hK hM
  have hsq : (Real.sqrt (K * M))^2 = K * M := Real.sq_sqrt hm
  have hroot : 0 ≤ Real.sqrt (K * M) := Real.sqrt_nonneg _
  by_contra hn
  push_neg at hn
  have hpos : 0 < s - K - Real.sqrt (K * M) := by linarith
  have hpos2 : 0 < s + Real.sqrt (K * M) := by linarith
  have hp := mul_pos hpos hpos2
  nlinarith [mul_nonneg hK hroot]

end Fleet661
