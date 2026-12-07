import WeightedTraceSound

/-! A weighted trace is a sum of actual nonnegative weights times physical
squared norms. This interface works for every finite family of unitary
characters, independently of conductor and real-root isolation. -/

open scoped BigOperators ComplexConjugate

namespace Erdos132.TraceCharacters

structure Family (I : Type*) where
  chi : I → ℤ → ℂ
  add : ∀ i a b, chi i (a+b) = chi i a * chi i b
  zero : ∀ i, chi i 0 = 1
  neg : ∀ i a, chi i (-a) = conj (chi i a)

/-- Actual complex unit directions give the signed-power characters above. -/
noncomputable def ofUnits {I : Type*} (u : I → ℂ) (nz : ∀ i, u i ≠ 0)
    (inverse : ∀ i, conj (u i) = (u i)⁻¹) : Family I where
  chi i k := (u i)^k
  add i a b := zpow_add₀ (nz i) a b
  zero i := zpow_zero _
  neg i a := by rw [zpow_neg, map_zpow₀, inverse, inv_zpow]

variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def coefficient (F : Family I) (v : ℤ) (t : ℕ) (k : ℤ) : ℂ :=
  ∑ i, ((Complex.normSq (1 + F.chi i v) : ℝ) : ℂ)^t * F.chi i k

theorem recurrence (F : Family I) (v k : ℤ) (t : ℕ) :
    coefficient F v (t+1) k =
      2*coefficient F v t k + coefficient F v t (k+v) + coefficient F v t (k-v) := by
  have wt (i) : ((Complex.normSq (1+F.chi i v) : ℝ):ℂ) =
      2 + F.chi i v + F.chi i (-v) := by
    have c : F.chi i v * F.chi i (-v) = 1 := by rw [← F.add,add_neg_cancel,F.zero]
    rw [← Complex.mul_conj]
    simp only [map_add,map_one,← F.neg]
    linear_combination c
  unfold coefficient
  rw [Finset.mul_sum, ←Finset.sum_add_distrib, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ,sub_eq_add_neg,F.add,F.add]
  simp only [wt]
  ring

theorem energy (F : Family I) (v : ℤ) (t : ℕ) (word : J → ℤ) :
    (∑ i, ((Complex.normSq (1+F.chi i v):ℝ):ℂ)^t *
      ((Complex.normSq (∑ u, F.chi i (word u)) : ℝ):ℂ)) =
      ∑ u, ∑ w, coefficient F v t (word u-word w) := by
  unfold coefficient
  simp only [← Complex.mul_conj, map_sum, Finset.sum_mul, Finset.mul_sum,
    sub_eq_add_neg, F.add, F.neg]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]

end Erdos132.TraceCharacters

#print axioms Erdos132.TraceCharacters.recurrence
#print axioms Erdos132.TraceCharacters.energy
