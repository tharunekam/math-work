example (d n k : ℕ) (hd : 0 < d) (hk : k ≤ n) :
    (_root_.A086811Review.normalizedCyclotomic d).coeff k =
      (∏ i : Fin n, ∑ j : Fin (n + 1),
        Polynomial.monomial (((i : ℕ) + 1) * (j : ℕ))
          (_root_.OMA.Research.A086811.factorCoeff
            (_root_.A086811Review.mobiusQuotient d ((i : ℕ) + 1)) (j : ℕ))).coeff k := by
  exact _root_.A086811Review.normalizedCyclotomic_coeff_eq_finite_product d n k hd hk

example (d n : ℕ) (hd : 0 < d) (hn : 2 ≤ n) :
    (Polynomial.cyclotomic d ℤ).coeff n =
      (∏ i : Fin n, ∑ j : Fin (n + 1),
        Polynomial.monomial (((i : ℕ) + 1) * (j : ℕ))
          (_root_.OMA.Research.A086811.factorCoeff
            (_root_.A086811Review.mobiusQuotient d ((i : ℕ) + 1)) (j : ℕ))).coeff n := by
  exact _root_.A086811Review.cyclotomic_coeff_eq_finite_product d n hd hn

example (d n q : ℕ) (hd : 0 < d) (hn : 2 ≤ n)
    (hq : q.Prime) (hnq : n < q) (hqd : ¬ q ∣ d) :
    (Polynomial.cyclotomic d ℤ + Polynomial.cyclotomic (d * q) ℤ).coeff n =
      ((∏ i : Fin n, ∑ j : Fin (n + 1),
        Polynomial.monomial (((i : ℕ) + 1) * (j : ℕ))
          (_root_.OMA.Research.A086811.factorCoeff
            (_root_.A086811Review.mobiusQuotient d ((i : ℕ) + 1)) (j : ℕ))) +
       (∏ i : Fin n, ∑ j : Fin (n + 1),
        Polynomial.monomial (((i : ℕ) + 1) * (j : ℕ))
          (_root_.OMA.Research.A086811.factorCoeff
            (-_root_.A086811Review.mobiusQuotient d ((i : ℕ) + 1)) (j : ℕ)))).coeff n := by
  exact _root_.A086811Review.cyclotomic_pair_coeff_eq_finite_products d n q hd hn hq hnq hqd
