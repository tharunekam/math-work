import RayOriginalMinimum

open scoped BigOperators
namespace VegaRayPolicies.ExactPath
open W113Vega13
open W113Vega13.AffineSelectors (energy)
open VegaC00Sharp (ray)
open Semantics (minimumCost)

theorem left_gap (t : ℝ) (cut : t ≤ 13/18) :
    minimumCost t - 1/82 = 328 * (t - 26/41)^2 / 16900 := by
  rw [minimumCost, if_pos cut]
  ring

theorem right_gap_from_switch (t : ℝ) (cut : 13/18 < t) :
    minimumCost t - 1/81 = (t - 13/18) * (260 + 40 * (t + 13/18)) / 16900 := by
  rw [minimumCost, if_neg (not_le.mpr cut)]
  ring

theorem switch_gap : minimumCost (13/18) - 1/82 = 1/6642 := by
  norm_num [minimumCost]

private theorem right_strict (t : ℝ) (cut : 13/18 < t) : 1/82 < minimumCost t := by
  have d : 0 ≤ t - 13/18 := sub_nonneg.mpr cut.le
  have pos : 0 ≤ 260 + 40 * (t + 13/18) := by linarith only [cut]
  have h : 0 ≤ minimumCost t - 1/81 := by
    rw [right_gap_from_switch t cut]
    exact div_nonneg (mul_nonneg d pos) (by norm_num)
  linarith only [h]

/-- The sharp lower envelope has one global minimum on the physical ray. -/
theorem minimumCost_lower (t : ℝ) : 1/82 ≤ minimumCost t := by
  by_cases cut : t ≤ 13/18
  · apply sub_nonneg.mp
    rw [left_gap t cut]
    exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num)
  · exact (right_strict t (lt_of_not_ge cut)).le

theorem minimumCost_eq_iff (t : ℝ) : minimumCost t = 1/82 ↔ t = 26/41 := by
  constructor
  · intro h
    by_cases cut : t ≤ 13/18
    · have zero : 328 * (t - 26/41)^2 / 16900 = 0 := by
        rw [← left_gap t cut, h, sub_self]
      have sq : (t - 26/41)^2 = 0 := by linarith only [zero]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp sq)
    · exact ((right_strict t (lt_of_not_ge cut)).ne h.symm).elim
  · rintro rfl
    norm_num [minimumCost]

/-- A literal half of the original weighted graph realizes the global value exactly
at the unique minimizing parameter. -/
theorem original_attains_global_iff (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (∃ s : Vertex → ℝ, (∀ v, 0 ≤ s v ∧ s v ≤ ray t (FlatVega.flatten v)) ∧
      (∑ v, s v) = 1/2 ∧ energy Adj s / 2 = 1/82) ↔ t = 26/41 := by
  constructor
  · rintro ⟨s, hs, hm, cost⟩
    have h := original_lower t h0 h1 s hs hm
    rw [cost] at h
    exact (minimumCost_eq_iff t).mp (le_antisymm h (minimumCost_lower t))
  · intro h
    obtain ⟨s, hs, hm, cost⟩ := (original_exact_minimum t h0 h1).1
    exact ⟨s, hs, hm, cost.trans ((minimumCost_eq_iff t).mpr h)⟩

theorem original_global_attained :
    ∃ s : Vertex → ℝ, (∀ v, 0 ≤ s v ∧ s v ≤ ray (26/41) (FlatVega.flatten v)) ∧
      (∑ v, s v) = 1/2 ∧ energy Adj s / 2 = 1/82 :=
  (original_attains_global_iff (26/41) (by norm_num) (by norm_num)).mpr rfl

end VegaRayPolicies.ExactPath
#print axioms VegaRayPolicies.ExactPath.minimumCost_lower
#print axioms VegaRayPolicies.ExactPath.minimumCost_eq_iff
#print axioms VegaRayPolicies.ExactPath.original_attains_global_iff
#print axioms VegaRayPolicies.ExactPath.original_global_attained
