import Mathlib

/-!
Coefficient transport from a finite family of integral formal power series
to finite polynomials, and exact coefficients of one bounded monomial factor.
Project: tharunekam/open-math-agents. Native verification is pending.
-/

open scoped BigOperators

namespace A086811Review

/-- Agreement through a fixed degree is preserved by a finite product, even
when one side is represented by power series and the other by polynomials. -/
theorem powerSeries_product_coefficients_eq {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (n : ℕ) (f : ι → PowerSeries ℤ) (g : ι → Polynomial ℤ)
    (hfactor : ∀ i ∈ s, ∀ k ≤ n, PowerSeries.coeff k (f i) = (g i).coeff k) :
    ∀ k ≤ n, PowerSeries.coeff k (∏ i ∈ s, f i) = (∏ i ∈ s, g i).coeff k := by
  classical
  revert hfactor
  induction s using Finset.induction_on with
  | empty =>
      intro hfactor k hk
      simp [Polynomial.coeff_one, PowerSeries.coeff_one]
  | @insert i s hi ih =>
      intro hfactor k hk
      simp only [Finset.prod_insert hi, PowerSeries.coeff_mul, Polynomial.coeff_mul]
      apply Finset.sum_congr rfl
      intro ab hab
      have hab' : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have hs : ∀ j ∈ s, ∀ t ≤ n,
          PowerSeries.coeff t (f j) = (g j).coeff t := by
        intro j hj t ht
        exact hfactor j (Finset.mem_insert_of_mem hj) t ht
      rw [hfactor i (Finset.mem_insert_self i s) ab.1 (by omega),
        ih hs ab.2 (by omega)]

/-- Positive part size makes each degree correspond to at most one bounded
multiplicity. The bound k <= n guarantees that its multiplicity is included. -/
theorem finite_monomial_factor_coeff (e n k : ℕ) (c : ℕ → ℤ)
    (he : 0 < e) (hk : k ≤ n) :
    (∑ j : Fin (n + 1), Polynomial.monomial (e * (j : ℕ)) (c j)).coeff k =
      if e ∣ k then c (k / e) else 0 := by
  classical
  change (Polynomial.lcoeff ℤ k)
      (∑ j : Fin (n + 1), Polynomial.monomial (e * (j : ℕ)) (c j)) = _
  rw [map_sum]
  change (∑ j : Fin (n + 1),
    (Polynomial.monomial (e * (j : ℕ)) (c j)).coeff k) = _
  simp only [Polynomial.coeff_monomial]
  by_cases hdiv : e ∣ k
  · rw [if_pos hdiv]
    have hbound : k / e < n + 1 := by
      have hle : k / e ≤ k := Nat.div_le_self k e
      omega
    let j0 : Fin (n + 1) := ⟨k / e, hbound⟩
    have hej : e * (j0 : ℕ) = k := Nat.mul_div_cancel' hdiv
    rw [Finset.sum_eq_single j0]
    · simpa [hej, j0]
    · intro j hj hjne
      have hne : e * (j : ℕ) ≠ k := by
        intro h
        have hv : (j : ℕ) = (j0 : ℕ) :=
          Nat.eq_of_mul_eq_mul_left he (h.trans hej.symm)
        exact hjne (Fin.ext hv)
      exact if_neg hne
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ j0))
  · rw [if_neg hdiv]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : e * (j : ℕ) ≠ k := by
      intro h
      exact hdiv ⟨(j : ℕ), h.symm⟩
    exact if_neg hne

end A086811Review
