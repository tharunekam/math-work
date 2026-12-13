import Mathlib

namespace Erdos552
open scoped BigOperators

/-- The quartic residual expansion does not require commutation with J. -/
theorem pronic_bulk_residual_expand {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J M A : Matrix ι ι ℚ) (L b : ℚ) :
    (J+M)*(J+M) - L • (J+M) + b • (A*(J+M)+(J+M)*A) =
      (M*M-L • M+b • (A*M+M*A)) +
      (J*J+J*M+M*J-L • J+b • (A*J+J*A)) := by
  simp only [add_mul, mul_add, smul_add]
  abel

/-- The signed spectral term for a quadratic of any trace t. -/
theorem pronic_bulk_general_root (x c d t : ℝ) (hx : x^2-t*x+c=0) :
    x*(d-x^2-x)*((d-x^2-x)-(d+c)) =
      -(t+1)*x^2*(d-x^2-x) := by
  have h : (d-x^2-x)-(d+c) = -(t+1)*x := by linarith only [hx]
  rw [h]
  ring

/-- Local diagonal formula with a binary surplus and a signed distance column. -/
theorem pronic_bulk_diagonal (p q u H d N L t : ℤ)
    (hu : u=0 ∨ u=1)
    (hp : p=N-1-d^2-d*u-H+q) :
    p+q+(1-u)^2-L*(1-u)-(t+1)*q =
      N-d^2-d*u-H-u+(1-t)*q-L*(1-u) := by
  rw [hp]
  rcases hu with h | h <;> rw [h] <;> ring

/-- Cross-class edges cannot exceed low-class triangle degrees plus high-class
    nontriangle degrees. This finite ledger uses a symmetric sub-adjacency. -/
theorem pronic_bulk_cross_triangle_capacity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H K : Finset ι) (A T : ι → ι → ℤ)
    (ht0 : ∀ i j, 0 ≤ T i j)
    (hta : ∀ i j, T i j ≤ A i j)
    (hs : ∀ i j, T i j = T j i) :
    (∑ i ∈ H, ∑ j ∈ K, A i j) ≤
      (∑ j ∈ K, ∑ i : ι, T j i) + (∑ i ∈ H, ∑ j : ι, (A i j - T i j)) := by
  have hT : (∑ i ∈ H, ∑ j ∈ K, T i j) ≤ (∑ j ∈ K, ∑ i : ι, T j i) := by
    calc
      _ = ∑ j ∈ K, ∑ i ∈ H, T j i := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        exact hs i j
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H)
          (fun i _ _ => ht0 j i)
  have hB : (∑ i ∈ H, ∑ j ∈ K, (A i j-T i j)) ≤
      (∑ i ∈ H, ∑ j : ι, (A i j-T i j)) := by
    apply Finset.sum_le_sum
    intro i _
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K)
      (fun j _ _ => sub_nonneg.mpr (hta i j))
  have heq : (∑ i ∈ H, ∑ j ∈ K, A i j) =
      (∑ i ∈ H, ∑ j ∈ K, T i j) +
        (∑ i ∈ H, ∑ j ∈ K, (A i j-T i j)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  linarith only [hT,hB,heq]

/-- Opposite-sign macroscopic residuals with positive triangle density must
    both have strictly positive outward shift coefficients. -/
theorem pronic_bulk_positive_shifts (a b p q rho : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 < rho)
    (hbal : a*p=b*q) (htri : 2*a*p+2*b*q=rho) :
    0 < a ∧ 0 < b ∧ 0 < p ∧ 0 < q := by
  have hap : 0 < a*p := by linarith only [hbal,htri,hr]
  have hbq : 0 < b*q := by linarith only [hbal,htri,hr]
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h hp)) hap
  · by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h hq)) hbq
  · by_contra! h
    have hz : p=0 := by linarith
    rw [hz,mul_zero] at hap
    exact (lt_irrefl _ hap)
  · by_contra! h
    have hz : q=0 := by linarith
    rw [hz,mul_zero] at hbq
    exact (lt_irrefl _ hbq)

end Erdos552

#print axioms Erdos552.pronic_bulk_residual_expand
#print axioms Erdos552.pronic_bulk_general_root
#print axioms Erdos552.pronic_bulk_diagonal
#print axioms Erdos552.pronic_bulk_cross_triangle_capacity
#print axioms Erdos552.pronic_bulk_positive_shifts
