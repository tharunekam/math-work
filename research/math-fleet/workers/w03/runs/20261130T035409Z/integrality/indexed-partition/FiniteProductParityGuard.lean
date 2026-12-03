example (M n : ℕ)
    (hM : 0 < M)
    (hn : 5 ≤ n)
    (hprimes : ∀ p : ℕ, p.Prime → Odd p → p ≤ n → p ∣ M) :
    Even (∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) *
      ((∏ i : _root_.Fin n, ∑ k : _root_.Fin (n + 1),
          _root_.Polynomial.monomial (((i : ℕ) + 1) * (k : ℕ))
            (_root_.OMA.Research.A086811.factorCoeff
              (if (i : ℕ) + 1 ∣ d then
                _root_.ArithmeticFunction.moebius (d / ((i : ℕ) + 1)) else (0 : ℤ))
              (k : ℕ))) +
        (∏ i : _root_.Fin n, ∑ k : _root_.Fin (n + 1),
          _root_.Polynomial.monomial (((i : ℕ) + 1) * (k : ℕ))
            (_root_.OMA.Research.A086811.factorCoeff
              (-(if (i : ℕ) + 1 ∣ d then
                _root_.ArithmeticFunction.moebius (d / ((i : ℕ) + 1)) else (0 : ℤ)))
              (k : ℕ)))).coeff n) :=
  _root_.A086811Review.finite_product_coefficient_weighted_sum_even
    M n hM hn hprimes
