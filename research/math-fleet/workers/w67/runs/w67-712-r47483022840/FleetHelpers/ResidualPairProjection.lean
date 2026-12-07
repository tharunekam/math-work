import Mathlib

open scoped BigOperators

namespace FleetHelpers.ResidualPairProjection

theorem weighted_regression {ι : Type*} [Fintype ι]
    (w x y : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (u : ℝ) :
    2 * u * (∑ i, w i * x i * y i) - u ^ 2 * (∑ i, w i * y i ^ 2)
      ≤ ∑ i, w i * x i ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [mul_nonneg (hw i) (sq_nonneg (x i - u * y i))]

theorem optimize_projection {gap K V : ℝ} (hV : 0 < V)
    (bounds : ∀ u : ℝ, 4 * u * K - 2 * u ^ 2 * V ≤ gap) :
    2 * K ^ 2 ≤ gap * V := by
  have h := bounds (K / V)
  have e : 4 * (K / V) * K - 2 * (K / V) ^ 2 * V = (2 * K ^ 2) / V := by
    field_simp [ne_of_gt hV]
    <;> ring
  rw [e] at h
  exact (div_le_iff₀ hV).mp h

theorem incoming_moment_expansion (A z t d j f : ℝ) :
    z * (A + t - z) + (2 - A) * (z - d) + 2 * j - 2 * f
      = z * (2 + t - z) + (A - 2) * d + 2 * j - 2 * f := by ring

theorem three_mark_residual_sum {z R h r : ℝ}
    (hOne : h ≤ 1) (hr : 0 ≤ r) (hSum : z ≤ R / 2 + (h - 1 / 2) * r) :
    2 * z - r ≤ R := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hOne) hr]

theorem four_mark_singleton_mass {a z s h : ℝ}
    (hMin : 2 * a - 4 + z ≤ s) (hMax : s ≤ h + 3 / 2) (hOne : h ≤ 1) :
    a ≤ 13 / 4 - z / 2 ∧ 2 * a - 11 / 2 + z ≤ h := by
  constructor <;> linarith

theorem heavy_residual_monotone {x h : ℝ} (hx : 4 / 5 ≤ x) (hh : x ≤ h) :
    (h - 1 / 2) * (1 - h) ≤ (x - 1 / 2) * (1 - x) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ h + x - 3 / 2 by linarith)]

end FleetHelpers.ResidualPairProjection
