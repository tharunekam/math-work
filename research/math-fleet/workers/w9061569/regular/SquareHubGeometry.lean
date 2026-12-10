import Mathlib

namespace Erdos552

open scoped BigOperators

theorem square_hub_no_cross_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A L : ι → ι → ℤ) (g : ι → ℤ) (i j ci cj : ι)
    (hdeg : g i = g j) (hdiff : ci ≠ cj)
    (hcomm : (∑ k, A i k * L k j) - (∑ k, L i k * A k j)
      = (g i - g j)*(1-A i j))
    (hLi : ∀ k, L i k = if k = ci then 1 else 0)
    (hLj : ∀ k, L k j = if k = cj then 1 else 0)
    (hAsym : ∀ u v, A u v = A v u)
    (hA : ∀ u v, 0 ≤ A u v ∧ A u v ≤ 1)
    (hai : A i ci = 1) (haj : A j cj = 1)
    (hcodeg : (∑ k, A i k * A j k) ≤ 1) :
    A i cj = 0 := by
  classical
  have h1 : (∑ k, A i k * L k j) = A i cj := by
    simp [hLj, mul_ite]
  have h2 : (∑ k, L i k * A k j) = A ci j := by
    simp [hLi, ite_mul]
  rw [h1, h2, hdeg, sub_self, zero_mul] at hcomm
  rw [hAsym ci j] at hcomm
  by_contra hn
  have hac : A i cj = 1 := by
    have h := hA i cj
    omega
  have hjc : A j ci = 1 := by omega
  have hsub : ({ci,cj} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun k => A i k * A j k)
    (fun k _ _ => mul_nonneg (hA i k).1 (hA j k).1)
  have hp : 2 ≤ (∑ k, A i k * A j k) := by
    simpa [hdiff, hai, haj, hac, hjc] using hsum
  omega

theorem square_hub_centered_propagation_matrix {ι : Type*} [Fintype ι]
    (A L : ι → ι → ℤ) (x y z ell g : ι → ℤ) (D delta : ℤ)
    (hg : ∀ i, g i = D+x i)
    (hAone : ∀ i, (∑ j, A i j) = g i)
    (hLone : ∀ i, (∑ j, L i j) = ell i)
    (hy : ∀ i, y i = (∑ j, A i j*x j)-1+x i)
    (hz : ∀ i, z i = y i+x i)
    (hell : ∀ i, ell i = (D-2)*(1-x i)-y i)
    (hA2x : ∀ i, (∑ j, A i j*(∑ k, A j k*x k))
      = delta+(g i-1)*x i-(∑ j, L i j*x j))
    (i : ι) :
    (∑ j, A i j*z j)-z i = delta+x i^2-3*x i-(∑ j, L i j*(1+x j)) := by
  have hAz : (∑ j, A i j*z j) =
      (∑ j, A i j*(∑ k, A j k*x k))-(∑ j, A i j)+2*(∑ j, A i j*x j) := by
    calc
      _ = ∑ j, (A i j*(∑ k, A j k*x k)-A i j+2*(A i j*x j)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hz,hy]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have hLsum : (∑ j, L i j*(1+x j)) = ell i+(∑ j, L i j*x j) := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib, hLone]
  rw [hAz,hLsum,hA2x i,hAone i,hg i,hz i,hell i]
  linarith only [hy i]

end Erdos552

#print axioms Erdos552.square_hub_no_cross_matrix
#print axioms Erdos552.square_hub_centered_propagation_matrix
