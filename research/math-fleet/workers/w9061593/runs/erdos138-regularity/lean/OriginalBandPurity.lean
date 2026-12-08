import Mathlib

open scoped BigOperators
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

/-- An averaged contaminating mass loss of εκ preserves relative purity
after the translated positive filter, without an ε/κ loss. -/
theorem many_pure_original_band_tests {J : Type*} (T : Finset J) (mass outside : J → ℝ)
    {κ ε p : ℝ} (kp : 0 ≤ κ) (ep : 0 < ε) (card : (T.card:ℝ) ≤ p)
    (cap : ∀ j ∈ T, mass j ≤ 1) (pos : ∀ j ∈ T, 0 ≤ outside j)
    (total : 3*κ*p/4 ≤ ∑ j ∈ T, mass j)
    (loss : (∑ j ∈ T, outside j) ≤ ε*κ*p) :
    3*κ*p/8 ≤ ((T.filter (fun j => κ/4 ≤ mass j ∧ outside j ≤ 8*ε*mass j)).card:ℝ) := by
  classical
  let good (j : J) := κ/4 ≤ mass j ∧ outside j ≤ 8*ε*mass j
  let B := T.filter good
  have den : 0 < 8*ε := by linarith
  have cover (j : J) (hj : j ∈ T) :
      mass j ≤ (if j ∈ B then (1:ℝ) else 0)+κ/4+outside j/(8*ε) := by
    have os := div_nonneg (pos j hj) den.le
    by_cases g : j ∈ B
    · rw [if_pos g]
      linarith [cap j hj]
    · rw [if_neg g,zero_add]
      by_cases mp : κ/4 ≤ mass j
      · have fail : ¬outside j ≤ 8*ε*mass j := fun h => g (mem_filter.mpr ⟨hj,mp,h⟩)
        have ub : mass j ≤ outside j/(8*ε) := by
          apply (le_div_iff₀ den).mpr
          linarith only [le_of_lt (lt_of_not_ge fail),mul_comm (mass j) (8*ε)]
        linarith
      · linarith [lt_of_not_ge mp]
  have cnt : (∑ j ∈ T, if j ∈ B then (1:ℝ) else 0)=(B.card:ℝ) := by
    rw [←sum_filter]
    have same : T.filter (fun j => j ∈ B)=B := by
      ext j
      simp only [mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨(filter_subset _ _) h,h⟩⟩
    rw [same]
    simp
  have weighted := sum_le_sum cover
  rw [sum_add_distrib,sum_add_distrib,cnt,←sum_div] at weighted
  simp only [sum_const,nsmul_eq_mul] at weighted
  have low : (T.card:ℝ)*(κ/4) ≤ p*(κ/4) := mul_le_mul_of_nonneg_right card (by positivity)
  have high : (∑ j ∈ T, outside j)/(8*ε) ≤ κ*p/8 := by
    apply (div_le_iff₀ den).mpr
    calc
      _ ≤ ε*κ*p := loss
      _ = _ := by ring
  have lossSum : (∑ j ∈ T, outside j/(8*ε)) ≤ κ*p/8 := by
    rw [←sum_div]
    exact high
  change 3*κ*p/8 ≤ (B.card:ℝ)
  nlinarith only [total,weighted,low,lossSum]

end E138Regularity.PhysicalProbeSampling
