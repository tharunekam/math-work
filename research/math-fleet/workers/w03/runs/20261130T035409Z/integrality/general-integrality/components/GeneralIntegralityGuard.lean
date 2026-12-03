example (M n q : ℕ) (hM : 0 < M) (hn : 5 ≤ n)
    (hprimes : ∀ p : ℕ, p.Prime → Odd p → p ≤ n → p ∣ M)
    (hq : q.Prime) (hnq : n < q) (hqM : ¬ q ∣ M) :
    Even (∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) *
      ((_root_.Polynomial.cyclotomic d ℤ).coeff n +
        (_root_.Polynomial.cyclotomic (d * q) ℤ).coeff n)) :=
  _root_.A086811Review.cyclotomic_weighted_numerator_even_of_prime_cover
    M n q hM hn hprimes hq hnq hqM

example (M n q : ℕ) (hM : 0 < M) (hn : 5 ≤ n)
    (hprimes : ∀ p : ℕ, p.Prime → Odd p → p ≤ n → p ∣ M)
    (hq : q.Prime) (hnq : n < q) (hqM : ¬ q ∣ M) :
    ∃ z : ℤ, (M : ℚ) * ∑ d ∈ M.divisors,
      ((_root_.Polynomial.cyclotomic d ℚ).coeff n +
        (_root_.Polynomial.cyclotomic (d * q) ℚ).coeff n) /
          (2 * (d : ℚ)) = (z : ℚ) :=
  _root_.A086811Review.cyclotomic_average_is_int_of_prime_cover
    M n q hM hn hprimes hq hnq hqM
