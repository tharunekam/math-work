import Mathlib

namespace FleetHelpers.OccupancyTailMoment

/-- The gap polynomial of two adjacent integer nodes is nonnegative. -/
theorem adjacent_gap_nonneg (h a : ℕ) :
    0 ≤ ((h : ℚ) - (a : ℚ)) * ((h : ℚ) - (a : ℚ) - 1) := by
  by_cases ha : h ≤ a
  · have hq : (h : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hq) (by linarith)
  · have hn : a + 1 ≤ h := by omega
    have hq : (a : ℚ) + 1 ≤ (h : ℚ) := by exact_mod_cast hn
    exact mul_nonneg (by linarith) (by linarith)

/-- Weighted quadratic gap over a finite tail. -/
theorem weighted_gap_nonneg (s : Finset ℕ) (e : ℕ → ℚ)
    (he : ∀ h ∈ s, 0 ≤ e h) (a : ℕ) :
    0 ≤ ∑ h ∈ s, e h * (((h : ℚ) - (a : ℚ)) *
      ((h : ℚ) - (a : ℚ) - 1)) := by
  exact Finset.sum_nonneg (fun h hh => mul_nonneg (he h hh) (adjacent_gap_nonneg h a))

/-- The adjacent-node weights vanish from the quadratic gap identity. -/
theorem anchor_gap (u a z x y T M V : ℚ)
    (h0 : z + x + y = T)
    (h1 : z * u + x * a + y * (a + 1) = M)
    (h2 : z * u ^ 2 + x * a ^ 2 + y * (a + 1) ^ 2 = V) :
    z * (u - a) * (u - a - 1) =
      V - (2 * a + 1) * M + a * (a + 1) * T := by
  rw [← h0, ← h1, ← h2]
  ring

/-- Positivity of the leftover anchor mass follows from the quadratic gap. -/
theorem anchor_mass_nonneg (z c g : ℚ) (hc : 0 < c)
    (hg : 0 ≤ g) (h : z * c = g) : 0 ≤ z := by
  by_contra! hz
  have hn : z * c < 0 := mul_neg_of_neg_of_pos hz hc
  linarith

/-- The signs of the quadratic interpolation remainder at integer arguments. -/
theorem interpolation_signs (h a D : ℕ) (hh : 1 ≤ h) (hD : h ≤ D) :
    0 ≤ ((h : ℚ) - 1) * (((h : ℚ) - (a : ℚ)) *
      ((h : ℚ) - (a : ℚ) - 1)) ∧
    ((h : ℚ) - (D : ℚ)) * (((h : ℚ) - (a : ℚ)) *
      ((h : ℚ) - (a : ℚ) - 1)) ≤ 0 := by
  have hq : (1 : ℚ) ≤ (h : ℚ) := by exact_mod_cast hh
  have hDq : (h : ℚ) ≤ (D : ℚ) := by exact_mod_cast hD
  exact ⟨mul_nonneg (sub_nonneg.mpr hq) (adjacent_gap_nonneg h a),
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hDq) (adjacent_gap_nonneg h a)⟩

end FleetHelpers.OccupancyTailMoment
