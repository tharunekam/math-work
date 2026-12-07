import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Erdos66.SquareRootBandEnergy

/-- Squaring a square-root error band separates its main term from a uniform constant. -/
theorem sq_le_of_abs_le_sqrt_add {e u C ε : ℝ} (hu : 0 ≤ u) (_hC : 0 ≤ C)
    (hε : 0 < ε) (he : |e| ≤ Real.sqrt u + C) :
    e ^ 2 ≤ (1 + ε) * u + (C ^ 2 + C ^ 2 / ε) := by
  have hs : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have hcross : 2 * Real.sqrt u * C ≤ ε * u + C ^ 2 / ε := by
    by_contra! h
    have hx := mul_lt_mul_of_pos_right h hε
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hε)] at hx
    have hsq : (ε * Real.sqrt u) ^ 2 = ε ^ 2 * u := by rw [mul_pow, hs]
    nlinarith [sq_nonneg (ε * Real.sqrt u - C)]
  have hlow := (abs_le.mp he).1
  have hhi := (abs_le.mp he).2
  have hpositive : 0 ≤ Real.sqrt u + C + e := by linarith
  have hcomplement : 0 ≤ Real.sqrt u + C - e := sub_nonneg.mpr hhi
  have hsq : e ^ 2 ≤ (Real.sqrt u + C) ^ 2 := by
    nlinarith [mul_nonneg hpositive hcomplement]
  nlinarith

/-- The finite energy bound for an error band of width sqrt(u) plus a constant. -/
theorem sum_sq_le {ι : Type*} (s : Finset ι) (u e : ι → ℝ) {C ε : ℝ}
    (hC : 0 ≤ C) (hε : 0 < ε) (hu : ∀ i ∈ s, 0 ≤ u i)
    (he : ∀ i ∈ s, |e i| ≤ Real.sqrt (u i) + C) :
    (∑ i ∈ s, e i ^ 2) ≤
      (1 + ε) * (∑ i ∈ s, u i) + (s.card : ℝ) * (C ^ 2 + C ^ 2 / ε) := by
  calc
    (∑ i ∈ s, e i ^ 2) ≤ ∑ i ∈ s, ((1 + ε) * u i + (C ^ 2 + C ^ 2 / ε)) :=
      Finset.sum_le_sum fun i hi => sq_le_of_abs_le_sqrt_add (hu i hi) hC hε (he i hi)
    _ = (1 + ε) * (∑ i ∈ s, u i) + (s.card : ℝ) * (C ^ 2 + C ^ 2 / ε) := by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, nsmul_eq_mul, mul_add]

/-- A positive multiplicative excess in energy forces a bound on average u. -/
theorem energy_excess_cap {ι : Type*} (s : Finset ι) (u e : ι → ℝ) {C δ : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hu : ∀ i ∈ s, 0 ≤ u i)
    (he : ∀ i ∈ s, |e i| ≤ Real.sqrt (u i) + C)
    (hexcess : (1 + δ) * (∑ i ∈ s, u i) ≤ ∑ i ∈ s, e i ^ 2) :
    (δ / 2) * (∑ i ∈ s, u i) ≤ (s.card : ℝ) * (C ^ 2 + 2 * C ^ 2 / δ) := by
  have hhalf : 0 < δ / 2 := by linarith
  have hupper := sum_sq_le s u e hC hhalf hu he
  have hrewrite : C ^ 2 / (δ / 2) = 2 * C ^ 2 / δ := by
    field_simp [ne_of_gt hδ]
  rw [hrewrite] at hupper
  linarith

end Erdos66.SquareRootBandEnergy

#print axioms Erdos66.SquareRootBandEnergy.sq_le_of_abs_le_sqrt_add
#print axioms Erdos66.SquareRootBandEnergy.sum_sq_le
#print axioms Erdos66.SquareRootBandEnergy.energy_excess_cap
