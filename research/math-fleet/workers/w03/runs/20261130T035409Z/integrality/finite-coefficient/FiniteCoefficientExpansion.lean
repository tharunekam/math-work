import Mathlib

/-!
Finite coefficient extraction for products of bounded monomial sums.
Project: tharunekam/open-math-agents. This is a standalone generic algebra
component of the A086811 partition expansion, not the cyclotomic identity or
a claim of full integrality. Native compiler verification is pending.
-/

open scoped BigOperators

namespace A086811Review

private theorem prod_monomial_over_finset {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℕ) (a : ι → ℤ) :
    (∏ i ∈ s, Polynomial.monomial (w i) (a i)) =
      Polynomial.monomial (∑ i ∈ s, w i) (∏ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, Polynomial.monomial_zero_one]
  | @insert i s hi ih =>
      simp only [Finset.prod_insert hi, Finset.sum_insert hi, ih,
        Polynomial.monomial_mul_monomial]

/-- Expanding a finite product and extracting one coefficient gives exactly
the multiplicity tuples with the specified total weighted degree. -/
theorem coeff_prod_finite_monomial_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K n : ℕ) (w : ι → ℕ) (c : ι → Fin (K + 1) → ℤ) :
    (∏ i : ι, ∑ k : Fin (K + 1),
      Polynomial.monomial (w i * (k : ℕ)) (c i k)).coeff n =
    ∑ m : ι → Fin (K + 1),
      if (∑ i : ι, w i * (m i : ℕ)) = n then ∏ i : ι, c i (m i) else 0 := by
  classical
  rw [Fintype.prod_sum]
  change (Polynomial.lcoeff ℤ n)
      (∑ m : ι → Fin (K + 1),
        ∏ i : ι, Polynomial.monomial (w i * (m i : ℕ)) (c i (m i))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  change (∏ i : ι, Polynomial.monomial (w i * (m i : ℕ)) (c i (m i))).coeff n = _
  rw [prod_monomial_over_finset]
  exact Polynomial.coeff_monomial_apply

/-- The coefficient of two such products is the sum of their paired
partition contributions, with the same explicit degree constraint. -/
theorem coeff_symmetrized_finite_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K n : ℕ) (w : ι → ℕ) (c₁ c₂ : ι → Fin (K + 1) → ℤ) :
    ((∏ i : ι, ∑ k : Fin (K + 1),
        Polynomial.monomial (w i * (k : ℕ)) (c₁ i k)) +
      (∏ i : ι, ∑ k : Fin (K + 1),
        Polynomial.monomial (w i * (k : ℕ)) (c₂ i k))).coeff n =
    ∑ m : ι → Fin (K + 1),
      if (∑ i : ι, w i * (m i : ℕ)) = n then
        (∏ i : ι, c₁ i (m i)) + (∏ i : ι, c₂ i (m i)) else 0 := by
  classical
  rw [Polynomial.coeff_add, coeff_prod_finite_monomial_sum,
    coeff_prod_finite_monomial_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases h : (∑ i : ι, w i * (m i : ℕ)) = n <;> simp [h]

end A086811Review
