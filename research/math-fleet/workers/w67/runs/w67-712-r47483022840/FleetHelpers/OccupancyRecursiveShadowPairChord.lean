import Mathlib

namespace FleetHelpers.OccupancyRecursiveShadowPairChord

/-- Pair-normalized endpoint chord for the two interior terms of the
four-factor nonnegative binomial expansion. -/
theorem pair_chord_four (a₂ a₃ a₄ : ℝ) (h₃ : 0 ≤ a₃) (h₄ : 0 ≤ a₄) :
    6 * a₂ ≤ 6 * a₂ + 4 * a₃ + a₄ ∧
    6 * (3 * a₂ + a₃) ≤ 3 * (6 * a₂ + 4 * a₃ + a₄) := by
  constructor <;> linarith

theorem steiner_below (m m₀ D L P : ℝ)
    (hm : m < m₀) (hD : 0 ≤ D) (hL : 0 < L) (hP : 0 < P) :
    m * L - D * P < m₀ * L := by
  have h₁ := mul_lt_mul_of_pos_right hm hL
  have h₂ := mul_nonneg hD hP.le
  linarith

theorem steiner_above (m m₀ D L P t : ℝ)
    (hm : m₀ < m) (hD : t * (m - m₀) ≤ D)
    (hP : 0 < P) (hL : L < t * P) :
    m * L - D * P < m₀ * L := by
  calc
    m * L - D * P ≤ m * L - (t * (m - m₀)) * P := by
      have h := mul_le_mul_of_nonneg_right hD hP.le
      linarith
    _ = m₀ * L + (m - m₀) * (L - t * P) := by ring
    _ < m₀ * L := by
      have h := mul_neg_of_pos_of_neg (sub_pos.mpr hm) (sub_neg.mpr hL)
      linarith

theorem steiner_excess (m D L P : ℝ) (hD : 0 < D) (hP : 0 < P) :
    m * L - D * P < m * L := by
  have h := mul_pos hD hP
  linarith

end FleetHelpers.OccupancyRecursiveShadowPairChord
