import Mathlib

namespace W16ConferenceSubsetMixing

/-- Two successive squared-norm bounds yield the subset discrepancy bound. -/
theorem discrepancy_square (m z L B : ℝ)
    (hm : 0 ≤ m) (hc : z ^ 2 ≤ m * L)
    (hL : L ≤ m * B) : z ^ 2 ≤ m ^ 2 * B := by
  calc
    z ^ 2 ≤ m * L := hc
    _ ≤ m * (m * B) := mul_le_mul_of_nonneg_left hL hm
    _ = m ^ 2 * B := by ring

/-- A relative loss budget transfers a signed average-degree inequality. -/
theorem retention_step (m d eta loss : ℝ)
    (hdegree : m - 1 - loss ≤ 2 * d)
    (hbudget : 1 + loss ≤ m * eta) :
    m * (1 - eta) / 2 ≤ d := by
  linarith

#print axioms discrepancy_square
#print axioms retention_step

end W16ConferenceSubsetMixing
