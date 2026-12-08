import Mathlib

open scoped BigOperators Pointwise
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

/-- The physical projection counts retained weight even when a right fiber
has arbitrarily many distinct original outputs. -/
theorem retained_weight_le_physical_projection {Z V : Type*} [Fintype Z] [Fintype V]
    (μ Y : Z × V → ℝ) (C : Finset (Z × V)) (np : ∀ i, 0 ≤ μ i)
    (dom : ∀ i, Y i ≤ μ i) (marg : ∀ z, (∑ v, μ (z,v)) ≤ 1) :
    (∑ x ∈ C, Y x) ≤ ((C.image Prod.fst).card:ℝ) := by
  classical
  let A := C.image Prod.fst
  have one (z : Z) : (∑ v : V, if (z,v) ∈ C then Y (z,v) else 0) ≤ if z ∈ A then 1 else 0 := by
    by_cases hz : z ∈ A
    · rw [if_pos hz]
      apply le_trans _ (marg z)
      apply sum_le_sum
      intro v _
      split_ifs <;> first | exact dom _ | exact np _
    · rw [if_neg hz]
      apply le_of_eq
      apply sum_eq_zero
      intro v _
      exact if_neg (fun mem => hz (mem_image_of_mem Prod.fst mem))
  calc
    _ = ∑ q : Z × V, if q ∈ C then Y q else 0 := by simp
    _ = ∑ z : Z, ∑ v : V, if (z,v) ∈ C then Y (z,v) else 0 := Fintype.sum_prod_type _
    _ ≤ ∑ z : Z, if z ∈ A then (1:ℝ) else 0 := sum_le_sum (fun z _ => one z)
    _ = _ := by simp [A]

theorem retained_weight_after_cut {X : Type*} [Fintype X]
    (Y : X → ℝ) (C : Finset X) {b ε : ℝ} (total : b=∑ x, Y x)
    (cut : (∑ x : X, if x ∈ C then 0 else Y x) ≤ ε*b) :
    (1-ε)*b ≤ ∑ x ∈ C, Y x := by
  classical
  have split : (∑ x ∈ C, Y x)+(∑ x : X, if x ∈ C then 0 else Y x)=b := by
    calc
      _ = (∑ x : X, if x ∈ C then Y x else 0)+(∑ x : X, if x ∈ C then 0 else Y x) := by simp
      _ = ∑ x : X, Y x := by
        rw [←sum_add_distrib]; apply sum_congr rfl
        intro x _
        by_cases hx : x ∈ C <;> simp [hx]
      _ = _ := total.symm
  linarith

theorem normalized_core_ratios {p b τ c proj diff : ℝ}
    (pp : 0 < p) (tp : 0 < τ) (t1 : τ ≤ 1) (bp : τ*p/2 ≤ b)
    (projCap : b/2 ≤ proj) (dom : proj ≤ c) (inDiff : c ≤ diff)
    (paths : diff*((b/2)*(τ*p/2)^2) ≤ (4*p/τ)^4)
    (dn : 0 ≤ diff) :
    diff ≤ (16384/τ^8)*c ∧ c ≤ (16384/τ^8)*proj := by
  have τp := mul_pos tp pp
  have z : 0 < (τ*p/4)*(τ*p/2)^2 := by positivity
  have diffBound : diff ≤ 4096*p/τ^7 := by
    apply (mul_le_mul_iff_right₀ z).mp
    calc
      _ ≤ diff*((b/2)*(τ*p/2)^2) := by
        apply mul_le_mul_of_nonneg_left _ dn
        exact mul_le_mul_of_nonneg_right (by linarith : τ*p/4 ≤ b/2) (sq_nonneg _)
      _ ≤ (4*p/τ)^4 := paths
      _ = _ := by field_simp [tp.ne']; ring
  have large : τ*p/4 ≤ proj := by linarith
  have ratio : diff ≤ (16384/τ^8)*proj := by
    calc
      _ ≤ 4096*p/τ^7 := diffBound
      _ = (16384/τ^8)*(τ*p/4) := by field_simp [tp.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left large (by positivity)
  exact ⟨ratio.trans (mul_le_mul_of_nonneg_left dom (by positivity)),inDiff.trans ratio⟩

end E138Regularity.PhysicalProbeSampling
