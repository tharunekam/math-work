import Mathlib

/-! Finite sufficient-statistic coalescence and a lower approximation by
componentwise minimum external profiles. Candidate helper, not the root. -/

namespace FleetHelpers.OccupancyCoalescence

open scoped BigOperators

theorem regroup {ι κ τ : Type*} [DecidableEq τ]
    (s : Finset ι) (v : Finset κ) (u : Finset τ)
    (f : ι → κ → τ) (w : ι → κ → ℚ) (g : τ → ℚ)
    (hf : ∀ i ∈ s, ∀ j ∈ v, f i j ∈ u) :
    (∑ z ∈ u, (∑ i ∈ s, ∑ j ∈ v,
      if f i j = z then w i j else 0) * g z) =
      ∑ i ∈ s, ∑ j ∈ v, w i j * g (f i j) := by
  calc
    _ = ∑ z ∈ u, ∑ i ∈ s, ∑ j ∈ v,
          (if f i j = z then w i j else 0) * g z := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_mul]
    _ = ∑ i ∈ s, ∑ j ∈ v, ∑ z ∈ u,
          (if f i j = z then w i j else 0) * g z := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_eq_single (f i j)]
      · simp
      · intro z hz hne
        simp [Ne.symm hne]
      · intro h
        exact (h (hf i hi j hj)).elim

def countConvolution (s t : Finset ℕ) (A B : ℕ → ℚ) (b : ℚ) (z : ℕ) : ℚ :=
  ∑ c ∈ s, ∑ d ∈ t, if c + d = z then A c * B d * b ^ (c * d) else 0

theorem count_coalesce (s t u : Finset ℕ) (A B G : ℕ → ℚ) (b : ℚ)
    (h : ∀ c ∈ s, ∀ d ∈ t, c + d ∈ u) :
    (∑ z ∈ u, countConvolution s t A B b z * G z) =
      ∑ c ∈ s, ∑ d ∈ t, (A c * B d * b ^ (c * d)) * G (c + d) := by
  exact regroup s t u (fun c d => c + d) (fun c d => A c * B d * b ^ (c * d)) G h

theorem min_profile_bound (x y w : ℚ) (c d : ℕ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) :
    w * (min x y) ^ (c + d) ≤ w * (x ^ c * y ^ d) := by
  rw [pow_add, ← mul_assoc w]
  have hm : 0 ≤ min x y := le_min hx hy
  have hcx : min x y ^ c ≤ x ^ c := pow_le_pow_left₀ hm (min_le_left _ _) _
  have hdy : min x y ^ d ≤ y ^ d := pow_le_pow_left₀ hm (min_le_right _ _) _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hcx hdy (pow_nonneg hm _) (pow_nonneg hx _)) hw

end FleetHelpers.OccupancyCoalescence
