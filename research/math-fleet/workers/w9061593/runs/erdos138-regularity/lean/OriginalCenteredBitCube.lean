import OriginalSquareRootThreeSampling
import OriginalGowersIndicatorPartitionTransfer

open Finset
open scoped BigOperators

namespace E138Regularity.GowersIndicatorTransfer

/-- One good high-cube outcome is an actual positive probability atom; it consequently
has every forced original site color when used with the product measure. -/
theorem exists_good_positive_atom_with_cube {Ω : Type*} [Fintype Ω]
    (w score : Ω → ℝ) (bad : Finset Ω) (threshold : ℝ)
    (weight : ∀ x, 0 ≤ w x) (total : ∑ x, w x = 1)
    (bounded : ∀ x, score x ≤ 1) (pos : 0 ≤ threshold)
    (lower : threshold + ∑ x ∈ bad, w x < ∑ x, w x * score x) :
    ∃ x, x ∉ bad ∧ 0 < w x ∧ threshold < score x := by
  classical
  let enlarged := bad ∪ univ.filter (fun x => w x = 0)
  have subset : bad ⊆ enlarged := Finset.subset_union_left
  have mass : ∑ x ∈ bad, w x = ∑ x ∈ enlarged, w x := by
    apply Finset.sum_subset subset
    intro x entered original
    exact (Finset.mem_filter.mp ((Finset.mem_union.mp entered).resolve_left original)).2
  obtain ⟨x,good,high⟩ := exists_good_outcome_with_cube w score enlarged threshold
    weight total bounded pos (by rwa [← mass])
  have live : w x ≠ 0 := fun zero =>
    good (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_univ _,zero⟩))
  exact ⟨x,fun hx => good (subset hx),lt_of_le_of_ne (weight x) live.symm,high⟩

/-- The honest centered indicator, preserving the same δ on and off the origin interval,
has exactly its prescribed site mean under the actual Bernoulli law. -/
theorem weighted_centered_bit (r δ : ℝ) :
    ∑ b : Bool, siteWeight r b * (sampledBit b-δ) = (r+1)/2 - δ := by
  rw [Fintype.sum_bool]
  simp only [siteWeight,measuredSign,sampledBit,if_true,Bool.false_eq_true,if_false,
    one_mul,neg_one_mul]
  ring

/-- The exact centered-bit moment for a true cube, with one factor for each physical
vertex and no repeated site, including prescribed 0/1 boundary sites. -/
theorem actual_injective_centered_indicator_moment {X K : Type*} [Fintype X] [DecidableEq X]
    [Fintype K] (F : X → ℝ) (δ : ℝ) (v : K → X) (injective : Function.Injective v) :
    (∑ z : X → Bool, (∏ x, siteWeight (F x) (z x)) *
      ∏ j, (sampledBit (z (v j)) - δ)) = ∏ j, ((F (v j)+1)/2-δ) := by
  classical
  let S := Finset.univ.image v
  have product (g : X → ℝ) :
      (∏ x : X, if x ∈ S then g x else 1) = ∏ j, g (v j) := by
    rw [← Finset.prod_filter]
    have filter : (Finset.univ.filter fun x : X => x ∈ S) = S := by ext x; simp
    rw [filter]
    exact Finset.prod_image injective.injOn
  let W (x : X) (b : Bool) := siteWeight (F x) b * (if x ∈ S then sampledBit b - δ else 1)
  calc
    _ = ∑ z : X → Bool, ∏ x, W x (z x) := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [W,Finset.prod_mul_distrib,product]
    _ = ∏ x, ∑ b : Bool, W x b := (Fintype.prod_sum W).symm
    _ = ∏ x, if x ∈ S then (F x+1)/2-δ else 1 := by
      apply Finset.prod_congr rfl
      intro x _
      by_cases hx : x ∈ S
      · simp only [W,if_pos hx,weighted_centered_bit]
      · simp only [W,if_neg hx,mul_one,site_weight_total]
    _ = _ := product _

end E138Regularity.GowersIndicatorTransfer
