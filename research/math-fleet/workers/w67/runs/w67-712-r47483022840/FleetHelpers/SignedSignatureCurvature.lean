import Mathlib

open scoped BigOperators

namespace FleetHelpers.SignedSignatureCurvature

theorem positive_sum_selects_same_sign {ι : Type*} (S : Finset ι)
    (left right marginal : ι → ℝ)
    (hn : ∀ e ∈ S, 0 ≤ marginal e)
    (hp : 0 < ∑ e ∈ S, left e * right e * marginal e) :
    ∃ e ∈ S, 0 < left e * right e ∧ 0 < marginal e := by
  classical
  by_contra h
  have hall : ∀ e ∈ S, left e * right e * marginal e ≤ 0 := by
    intro e he
    by_cases hsign : 0 < left e * right e
    · have hz : marginal e = 0 :=
        le_antisymm (le_of_not_gt (fun hm => h ⟨e, he, hsign, hm⟩)) (hn e he)
      simp [hz]
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hsign) (hn e he)
  exact (not_lt_of_ge (Finset.sum_nonpos hall)) hp

theorem affordable_pair_of_positive_curvature {ι : Type*} (S : Finset ι)
    (left right marginal cost : ι → ℝ) (budget : ℝ)
    (hn : ∀ e ∈ S, 0 ≤ marginal e)
    (ha : ∀ e ∈ S, 0 < marginal e → cost e ≤ budget)
    (hp : 0 < ∑ e ∈ S, left e * right e * marginal e) :
    ∃ e ∈ S, 0 < left e * right e ∧ cost e ≤ budget := by
  obtain ⟨e, he, hs, hm⟩ := positive_sum_selects_same_sign S left right marginal hn hp
  exact ⟨e, he, hs, ha e he hm⟩

end FleetHelpers.SignedSignatureCurvature
