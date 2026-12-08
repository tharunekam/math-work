import Mathlib

open scoped BigOperators
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

/-- Remove vertices with too many poorly connected partners. Every surviving
pair has a large actual common-intermediate mass, while the removed original
weight is at most ε of the total. -/
theorem trim_weighted_poor_partners {X : Type*} [Fintype X]
    (Y : X → ℝ) (poor : X → X → Prop) {ε : ℝ} (ep : 0 < ε)
    (np : ∀ x, 0 ≤ Y x) (bp : 0 < ∑ x, Y x)
    (badMass : (∑ x, ∑ y, if poor x y then Y x*Y y else 0) ≤ ε^2*(∑ x, Y x)^2) :
    let b := ∑ x, Y x
    ∃ C : Finset X, (∀ x ∈ C, 0 < Y x) ∧
      (∑ x : X, if x ∈ C then 0 else Y x) ≤ ε*b ∧
      ∀ x ∈ C, ∀ y ∈ C,
        (1-2*ε)*b ≤ ∑ w : X, if ¬poor x w ∧ ¬poor y w then Y w else 0 := by
  classical
  intro b
  let deg (x : X) := ∑ w : X, if poor x w then Y w else 0
  let C := univ.filter fun x => 0 < Y x ∧ deg x ≤ ε*b
  have nd (x : X) : 0 ≤ deg x := sum_nonneg (fun w _ => by split_ifs <;> first | exact np w | norm_num)
  have total : (∑ x, Y x*deg x) ≤ ε^2*b^2 := by
    apply le_trans _ badMass
    apply le_of_eq
    apply sum_congr rfl
    intro x _
    dsimp only [deg]
    rw [mul_sum]
    apply sum_congr rfl
    intro w _
    by_cases h : poor x w <;> simp [h]
  have point (x : X) : (if x ∈ C then 0 else Y x)*(ε*b) ≤ Y x*deg x := by
    by_cases keep : x ∈ C
    · simp [keep,mul_nonneg (np x) (nd x)]
    · rw [if_neg keep]
      by_cases live : 0 < Y x
      · have large : ε*b < deg x := lt_of_not_ge (fun h => keep (mem_filter.mpr ⟨mem_univ _,live,h⟩))
        exact mul_le_mul_of_nonneg_left large.le (np x)
      · have zero : Y x=0 := le_antisymm (le_of_not_gt live) (np x)
        simp [zero]
  refine ⟨C,(fun x hx => (mem_filter.mp hx).2.1),?_,?_⟩
  · apply (mul_le_mul_iff_left₀ (mul_pos ep bp)).mp
    calc
      _ = ∑ x : X, (if x ∈ C then 0 else Y x)*(ε*b) := sum_mul _ _ _
      _ ≤ ∑ x, Y x*deg x := sum_le_sum (fun x _ => point x)
      _ ≤ ε^2*b^2 := total
      _ = _ := by ring
  · intro x hx y hy
    have split (w : X) : Y w ≤ (if ¬poor x w ∧ ¬poor y w then Y w else 0)+
        (if poor x w then Y w else 0)+(if poor y w then Y w else 0) := by
      by_cases h1 : poor x w <;> by_cases h2 : poor y w <;> simp [h1,h2,np]
    have bound := sum_le_sum (s := univ) (fun w _ => split w)
    rw [sum_add_distrib,sum_add_distrib] at bound
    change b ≤ (∑ w : X, if ¬poor x w ∧ ¬poor y w then Y w else 0)+deg x+deg y at bound
    have dx := (mem_filter.mp hx).2.2
    have dy := (mem_filter.mp hy).2.2
    linarith

/-- A pair with a substantial true joint weighted neighborhood has many
distinct original witnesses on which both popular edges pass the cutoff. -/
theorem popular_original_common_neighbors {I : Type*} [Fintype I]
    (L r s : I → ℝ) {p τ : ℝ} (_pp : 0 < p) (tp : 0 ≤ τ)
    (nl : ∀ i, 0 ≤ L i) (cl : ∀ i, L i ≤ 1) (nr : ∀ i, 0 ≤ r i) (cr : ∀ i, r i ≤ 1)
    (ns : ∀ i, 0 ≤ s i) (cs : ∀ i, s i ≤ 1) (mass : (∑ i, L i) ≤ p)
    (common : τ*p ≤ ∑ i, L i*(r i*s i)) :
    τ*p/2 ≤ ((univ.filter fun i => τ/4 ≤ r i ∧ τ/4 ≤ s i).card : ℝ) := by
  classical
  let H := univ.filter fun i => τ/4 ≤ r i ∧ τ/4 ≤ s i
  have point (i : I) : L i*(r i*s i) ≤ (if i ∈ H then 1 else 0)+(τ/4)*L i := by
    have spare := mul_nonneg (div_nonneg tp (by norm_num : (0:ℝ)≤4)) (nl i)
    by_cases h : i ∈ H
    · rw [if_pos h]
      have upper : r i*s i ≤ 1 := by simpa using mul_le_mul (cr i) (cs i) (ns i) zero_le_one
      have cut := mul_le_mul_of_nonneg_left upper (nl i)
      linarith [cl i]
    · rw [if_neg h,zero_add,mul_comm (τ/4)]
      apply mul_le_mul_of_nonneg_left _ (nl i)
      have either : r i < τ/4 ∨ s i < τ/4 := by
        by_contra! both
        exact h (mem_filter.mpr ⟨mem_univ _,both⟩)
      rcases either with hr | hs
      · exact (show r i*s i ≤ r i by simpa using mul_le_mul_of_nonneg_left (cs i) (nr i)).trans hr.le
      · exact (show r i*s i ≤ s i by simpa using mul_le_mul_of_nonneg_right (cr i) (ns i)).trans hs.le
  have both := common.trans (sum_le_sum (fun i _ => point i))
  rw [sum_add_distrib,←mul_sum] at both
  have cost := mul_le_mul_of_nonneg_left mass (div_nonneg tp (by norm_num : (0:ℝ)≤4))
  have size : (∑ i : I, if i ∈ H then (1:ℝ) else 0)=(H.card:ℝ) := by simp
  rw [size] at both
  change τ*p/2 ≤ (H.card:ℝ)
  linarith [mul_nonneg tp _pp.le]

end E138Regularity.PhysicalProbeSampling
