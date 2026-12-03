/-!
Finite polynomial parity from the exact finite coefficient grid and indexed
partition parity. Append after both dependency sources and IndexedPartitionTail.
This is not yet the cyclotomic coefficient identity or full A086811 integrality.
-/

open scoped BigOperators

namespace A086811Review

/-- The degree-n coefficient of the finite pair of products has an even
weighted divisor sum. Each product uses weights 1 through n and multiplicities
0 through n, exactly as in the bounded coefficient grid. -/
theorem finite_product_coefficient_weighted_sum_even
    (M n : ℕ)
    (hM : 0 < M)
    (hn : 5 ≤ n)
    (hprimes : ∀ p : ℕ, p.Prime → Odd p → p ≤ n → p ∣ M) :
    Even (∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) *
      ((∏ i : Fin n, ∑ k : Fin (n + 1),
          Polynomial.monomial (((i : ℕ) + 1) * (k : ℕ))
            (_root_.OMA.Research.A086811.factorCoeff
              (mobiusQuotient d ((i : ℕ) + 1)) (k : ℕ))) +
        (∏ i : Fin n, ∑ k : Fin (n + 1),
          Polynomial.monomial (((i : ℕ) + 1) * (k : ℕ))
            (_root_.OMA.Research.A086811.factorCoeff
              (-mobiusQuotient d ((i : ℕ) + 1)) (k : ℕ)))).coeff n) := by
  classical
  let F : ℕ → (Fin n → Fin (n + 1)) → ℤ := fun d m =>
    if (∑ i : Fin n, ((i : ℕ) + 1) * (m i : ℕ)) = n then
      ((M / d : ℕ) : ℤ) *
        _root_.OMA.Research.A086811.symmetrizedContribution Finset.univ
          (fun i : Fin n => mobiusQuotient d ((i : ℕ) + 1))
          (fun i => (m i : ℕ))
    else 0
  apply even_iff_two_dvd.mpr
  refine _root_.OMA.Research.A086811.two_dvd_sum_of_partition_expansion
    M.divisors (Finset.univ : Finset (Fin n → Fin (n + 1))) _ F ?_ ?_
  · intro d hd
    rw [coeff_symmetrized_finite_product, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hdegree : (∑ i : Fin n, ((i : ℕ) + 1) * (m i : ℕ)) = n
    · simp only [F, if_pos hdegree,
        _root_.OMA.Research.A086811.symmetrizedContribution]
    · simp only [F, if_neg hdegree, mul_zero]
  · intro m hm
    by_cases hdegree : (∑ i : Fin n, ((i : ℕ) + 1) * (m i : ℕ)) = n
    · have heven := indexed_partition_contribution_weighted_sum_even
        M n (Finset.univ : Finset (Fin n))
        (fun i => (i : ℕ) + 1) (fun i => (m i : ℕ)) hM
        (fun i _ => Nat.succ_pos (i : ℕ)) hdegree hn hprimes
      simpa only [F, if_pos hdegree] using (even_iff_two_dvd.mp heven)
    · simp only [F, if_neg hdegree, Finset.sum_const_zero, dvd_zero]

end A086811Review
