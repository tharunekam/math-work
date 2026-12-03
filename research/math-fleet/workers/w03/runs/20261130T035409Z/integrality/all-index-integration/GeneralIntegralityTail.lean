/-!
General all-index integrality composition for n>=5. Append after the finite
polynomial parity, cyclotomic coefficient bridge, and the existing checked
weighted-normalization and rational-coefficient interfaces.

This uses the exact rational cyclotomic formula. It assumes positive M,
coverage of all odd primes through n, and exclusion of the new prime q.
Primorial specialization and indices two, three, and four remain separate.
Native verification of this new composition is pending.
Project: tharunekam/open-math-agents only.
-/

open scoped BigOperators

namespace A086811Review

/-- The literal integer cyclotomic numerator has even parity at every
index at least five, whenever M contains every odd prime through that index. -/
theorem cyclotomic_weighted_numerator_even_of_prime_cover
    (M n q : ℕ) (hM : 0 < M) (hn : 5 ≤ n)
    (hprimes : ∀ p : ℕ, p.Prime → Odd p → p ≤ n → p ∣ M)
    (hq : q.Prime) (hnq : n < q) (hqM : ¬ q ∣ M) :
    Even (∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) *
      ((Polynomial.cyclotomic d ℤ).coeff n +
        (Polynomial.cyclotomic (d * q) ℤ).coeff n)) := by
  classical
  let P : ℕ → Polynomial ℤ := fun d =>
    (∏ i : Fin n, finiteCyclotomicFactor n ((i : ℕ) + 1)
      (mobiusQuotient d ((i : ℕ) + 1))) +
    (∏ i : Fin n, finiteCyclotomicFactor n ((i : ℕ) + 1)
      (-mobiusQuotient d ((i : ℕ) + 1)))
  have hcoeff : ∀ d ∈ M.divisors,
      (Polynomial.cyclotomic d ℤ).coeff n +
        (Polynomial.cyclotomic (d * q) ℤ).coeff n = (P d).coeff n := by
    intro d hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hqd : ¬ q ∣ d := by
      intro h
      exact hqM (dvd_trans h (Nat.mem_divisors.mp hd).1)
    simpa only [P, finiteCyclotomicFactor, Polynomial.coeff_add] using
      cyclotomic_pair_coeff_eq_finite_products d n q hd0 (by omega) hq hnq hqd
  have hsum :
      (∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) *
        ((Polynomial.cyclotomic d ℤ).coeff n +
          (Polynomial.cyclotomic (d * q) ℤ).coeff n)) =
      ∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) * (P d).coeff n := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [hcoeff d hd]
  rw [hsum]
  simpa only [P, finiteCyclotomicFactor] using
    finite_product_coefficient_weighted_sum_even M n hM hn hprimes

/-- Exact rational integrality under prime coverage, for every index n>=5.
No cyclotomic expansion, reciprocal identity, or numerator parity premise
is assumed. The denominator-clearing argument is the existing checked one. -/
theorem cyclotomic_average_is_int_of_prime_cover
    (M n q : ℕ) (hM : 0 < M) (hn : 5 ≤ n)
    (hprimes : ∀ p : ℕ, p.Prime → Odd p → p ≤ n → p ∣ M)
    (hq : q.Prime) (hnq : n < q) (hqM : ¬ q ∣ M) :
    ∃ z : ℤ, (M : ℚ) * ∑ d ∈ M.divisors,
      ((Polynomial.cyclotomic d ℚ).coeff n +
        (Polynomial.cyclotomic (d * q) ℚ).coeff n) /
          (2 * (d : ℚ)) = (z : ℚ) := by
  have hnum : (2 : ℤ) ∣ _root_.OMA.Research.A086811.weightedNumerator M
      (fun d => (Polynomial.cyclotomic d ℤ).coeff n +
        (Polynomial.cyclotomic (d * q) ℤ).coeff n) := by
    simpa only [_root_.OMA.Research.A086811.weightedNumerator] using
      (even_iff_two_dvd.mp
        (cyclotomic_weighted_numerator_even_of_prime_cover
          M n q hM hn hprimes hq hnq hqM))
  obtain ⟨z, hz⟩ :=
    _root_.OMA.Research.A086811.weightedAverage_is_int_of_even_numerator M
      (fun d => (Polynomial.cyclotomic d ℤ).coeff n +
        (Polynomial.cyclotomic (d * q) ℤ).coeff n) hnum
  exact ⟨z, (_root_.OMA.Research.A086811.RationalIntegrality.cyclotomic_average_eq_weightedAverage
    M n q).trans hz⟩

end A086811Review
