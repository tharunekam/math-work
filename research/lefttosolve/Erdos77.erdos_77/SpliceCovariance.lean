import Mathlib

/-!
Uncompiled development candidate, not an official proof of Erdős 77.
The two algebraic identities are components of the finite covariance
splice argument. Check with the exact frozen Lean/Mathlib pins before reuse.
-/

namespace Erdos77SpliceCovariance

open scoped BigOperators

theorem bernoulli_covariance_step (p f0 f1 g0 g1 : ℚ) :
    (p * f1 * g1 + (1 - p) * f0 * g0) -
      (p * f1 + (1 - p) * f0) * (p * g1 + (1 - p) * g0) =
    p * (1 - p) * (f1 - f0) * (g1 - g0) := by
  ring

/-- Separable interface load factorization. Probability weights can
be absorbed into the left factors a and c. -/
theorem separable_load_product
    {U V I J : Type*} [Fintype U] [Fintype V] [Fintype I] [Fintype J]
    (a : I → U → ℚ) (b : I → V → ℚ)
    (c : J → U → ℚ) (d : J → V → ℚ) :
    (∑ u, ∑ v, (∑ i, a i u * b i v) * (∑ j, c j u * d j v)) =
      ∑ i, ∑ j, (∑ u, a i u * c j u) * (∑ v, b i v * d j v) := by
  classical
  calc
    _ = ∑ u, ∑ v, ∑ i, ∑ j, (a i u * c j u) * (b i v * d j v) := by
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ u, ∑ i, ∑ v, ∑ j, (a i u * c j u) * (b i v * d j v) := by
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_comm
    _ = ∑ i, ∑ u, ∑ v, ∑ j, (a i u * c j u) * (b i v * d j v) := Finset.sum_comm
    _ = ∑ i, ∑ u, ∑ j, ∑ v, (a i u * c j u) * (b i v * d j v) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ u, ∑ v, (a i u * c j u) * (b i v * d j v) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]

theorem grid_example_strict_test :
    (1 : ℚ) ≤ 605 / 512 ∧
    (1600 : ℚ) * (141 / 16384)^2 < (1 - 605 / 1024)^2 := by
  norm_num

#print axioms bernoulli_covariance_step
#print axioms separable_load_product
#print axioms grid_example_strict_test

end Erdos77SpliceCovariance
