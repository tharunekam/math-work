import BilinearTransfer
import Transport

open Finset
open scoped BigOperators

namespace VegaMixture

variable {V G R : Type*} [Fintype V] [Fintype G] [Fintype R]

/-- The ordered adjacency form as a real bilinear map. Symmetry is unnecessary. -/
noncomputable def adjacencyBilinear (A : V → V → Prop) [DecidableRel A] :
    (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ := by
  classical
  refine LinearMap.mk₂ ℝ (VegaTransport.form A) ?_ ?_ ?_ ?_
  · intro x y z
    unfold VegaTransport.form
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : A i j <;> simp [h, add_mul, Pi.add_apply]
  · intro k x z
    unfold VegaTransport.form
    simp only [smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : A i j <;> simp [h, Pi.smul_apply, smul_eq_mul, mul_assoc]
  · intro x y z
    unfold VegaTransport.form
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : A i j <;> simp [h, mul_add, Pi.add_apply]
  · intro k x z
    unfold VegaTransport.form
    simp only [smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : A i j <;> simp [h, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- A graph specialization returning the capacity-bounded half-mass witness. -/
theorem exists_half_of_ordered_pairs [Nonempty R] (A : V → V → Prop) [DecidableRel A]
    (p : G → ℝ) (hp : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1)
    (c : G → V → ℝ) (x : R → G → V → ℝ) (K : ℝ)
    (hcap : ∀ r a i, 0 ≤ x r a i ∧ x r a i ≤ c a i)
    (hmass : ∀ r a, ∑ i, x r a i = 1/2)
    (hpair : ∀ a b, (∑ r, VegaTransport.form A (x r a) (x r b)) ≤ K) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ mix p c i) ∧ (∑ i, s i) = 1/2 ∧
      VegaTransport.form A s s ≤ K / (Fintype.card R : ℝ) := by
  obtain ⟨r, hc, hm, he⟩ := exists_mixed_row (adjacencyBilinear A) p hp h1 c x (1/2) K hcap hmass hpair
  exact ⟨mix p (x r), hc, hm, he⟩

end VegaMixture
#print axioms VegaMixture.exists_half_of_ordered_pairs
