import Mathlib

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

/-- The uniform measure on the translated progression b+[0,L)q is
dominated by four times the difference distribution of two endpoints
from [0,2L). The estimate allows wraparound and repeated points. -/
theorem progression_difference_domination {p : ℕ} [NeZero p] (b q : ZMod p)
    (L : ℕ) (F : ZMod p → ℝ) (positive : ∀ x, 0≤F x) :
    (L:ℝ)*(∑ j∈range L, F (b+q*(j:ZMod p))) ≤
      ∑ a∈range (2*L), ∑ d∈range (2*L), F (b+q*((d:ZMod p)-(a:ZMod p))) := by
  classical
  let row (a d : ℕ) := F (b+q*((d:ZMod p)-(a:ZMod p)))
  have cut (a : ℕ) (ha:a∈range L) :
      (∑ j∈range L, F (b+q*(j:ZMod p))) ≤ ∑ d∈range (2*L), row a d := by
    let D := (range L).image (fun j:ℕ => a+j)
    have inside : D⊆range (2*L) := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      have := mem_range.mp ha
      have := mem_range.mp hj
      apply mem_range.mpr
      omega
    have eq : ∑ d∈D, row a d = ∑ j∈range L, F (b+q*(j:ZMod p)) := by
      rw [show D=(range L).image (fun j:ℕ => a+j) from rfl,sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)]
      apply sum_congr rfl
      intro j _
      simp [row,Nat.cast_add]
    rw [← eq]
    exact sum_le_sum_of_subset_of_nonneg inside (fun d _ _ => positive _)
  have aggregated :=  sum_le_sum (s:=range L) (fun a ha => cut a ha)
  simp only [sum_const,card_range,nsmul_eq_mul] at aggregated
  exact aggregated.trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (show L≤2*L by omega)) (fun a _ _ => sum_nonneg fun d _ => positive _))

noncomputable def progressionMean {p : ℕ} [NeZero p] (b q : ZMod p)
    (L : ℕ) (F : ZMod p → ℝ) : ℝ :=
  (∑ j∈range L, F (b+q*(j:ZMod p)))/(L:ℝ)

noncomputable def progressionEndpointMean {p : ℕ} [NeZero p] (b q : ZMod p)
    (L : ℕ) (F : ZMod p → ℝ) : ℝ :=
  (∑ a∈range (2*L), ∑ d∈range (2*L), F (b+q*((d:ZMod p)-(a:ZMod p))))/(2*(L:ℝ))^2

theorem normalized_progression_domination {p : ℕ} [NeZero p] (b q : ZMod p)
    (L : ℕ) (hL : 0<L) (F : ZMod p → ℝ) (positive : ∀ x, 0≤F x) :
    progressionMean b q L F ≤ 4*progressionEndpointMean b q L F := by
  have pos : 0<(L:ℝ) := by exact_mod_cast hL
  have rhs : 0<(2*(L:ℝ))^2 := by positivity
  have bound := progression_difference_domination b q L F positive
  unfold progressionMean progressionEndpointMean
  rw [← mul_div_assoc,le_div_iff₀ rhs]
  calc
    _ = 4*((L:ℝ)*(∑ j∈range L, F (b+q*(j:ZMod p)))) := by field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (by norm_num)

end E138Regularity.Higher
