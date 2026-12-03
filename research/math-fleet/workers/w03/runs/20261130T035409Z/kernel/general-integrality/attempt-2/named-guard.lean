theorem MathFleetW03Guard.powerSeries_product_coefficients_eq {ι : Type*} [_root_.DecidableEq ι]
    (s : _root_.Finset ι) (n : ℕ)
    (f : ι → _root_.PowerSeries ℤ) (g : ι → _root_.Polynomial ℤ)
    (hfactor : ∀ i ∈ s, ∀ k ≤ n, _root_.PowerSeries.coeff k (f i) = (g i).coeff k) :
    ∀ k ≤ n, _root_.PowerSeries.coeff k (∏ i ∈ s, f i) = (∏ i ∈ s, g i).coeff k :=
  _root_.A086811Review.powerSeries_product_coefficients_eq s n f g hfactor

theorem MathFleetW03Guard.finite_monomial_factor_coeff (e n k : ℕ) (c : ℕ → ℤ) (he : 0 < e) (hk : k ≤ n) :
    (∑ j : _root_.Fin (n + 1),
      _root_.Polynomial.monomial (e * (j : ℕ)) (c j)).coeff k =
      if e ∣ k then c (k / e) else 0 :=
  _root_.A086811Review.finite_monomial_factor_coeff e n k c he hk

theorem MathFleetW03Guard.coeff_unit_inverse_eq_finite_geometric (U : (_root_.PowerSeries ℤ)ˣ) (e n k : ℕ)
    (he : 0 < e)
    (hu : (U : _root_.PowerSeries ℤ) = 1 - _root_.PowerSeries.X ^ e)
    (hk : k ≤ n) :
    _root_.PowerSeries.coeff k
        ((U⁻¹ : (_root_.PowerSeries ℤ)ˣ) : _root_.PowerSeries ℤ) =
      (∑ j : _root_.Fin (n + 1),
        _root_.Polynomial.monomial (e * (j : ℕ)) (1 : ℤ)).coeff k :=
  _root_.A086811Review.coeff_unit_inverse_eq_finite_geometric U e n k he hu hk

theorem MathFleetW03Guard.oneSubPowUnit_zpow_coeff_eq_finite_factor (e n k : ℕ) (z : ℤ) (he : 0 < e) (hk : k ≤ n)
    (hz : z = -1 ∨ z = 0 ∨ z = 1) :
    _root_.PowerSeries.coeff k
        ((_root_.A086811Review.oneSubPowUnit e ^ z :
          (_root_.PowerSeries ℤ)ˣ) : _root_.PowerSeries ℤ) =
      (∑ j : _root_.Fin (n + 1), _root_.Polynomial.monomial (e * (j : ℕ))
        (_root_.OMA.Research.A086811.factorCoeff z (j : ℕ))).coeff k :=
  _root_.A086811Review.oneSubPowUnit_zpow_coeff_eq_finite_factor e n k z he hk hz

theorem MathFleetW03Guard.normalizedCyclotomic_coeff_eq_finite_product (d n k : ℕ) (hd : 0 < d) (hk : k ≤ n) :
    (_root_.A086811Review.normalizedCyclotomic d).coeff k =
      (∏ i : Fin n, ∑ j : Fin (n + 1),
        Polynomial.monomial (((i : ℕ) + 1) * (j : ℕ))
          (_root_.OMA.Research.A086811.factorCoeff
            (_root_.A086811Review.mobiusQuotient d ((i : ℕ) + 1)) (j : ℕ))).coeff k := by
  exact _root_.A086811Review.normalizedCyclotomic_coeff_eq_finite_product d n k hd hk

theorem MathFleetW03Guard.cyclotomic_coeff_eq_finite_product (d n : ℕ) (hd : 0 < d) (hn : 2 ≤ n) :
    (Polynomial.cyclotomic d ℤ).coeff n =
      (∏ i : Fin n, ∑ j : Fin (n + 1),
        Polynomial.monomial (((i : ℕ) + 1) * (j : ℕ))
          (_root_.OMA.Research.A086811.factorCoeff
            (_root_.A086811Review.mobiusQuotient d ((i : ℕ) + 1)) (j : ℕ))).coeff n := by
  exact _root_.A086811Review.cyclotomic_coeff_eq_finite_product d n hd hn

theorem MathFleetW03Guard.cyclotomic_pair_coeff_eq_finite_products (d n q : ℕ) (hd : 0 < d) (hn : 2 ≤ n)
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

theorem MathFleetW03Guard.cyclotomic_weighted_numerator_even_of_prime_cover (M n q : ℕ) (hM : 0 < M) (hn : 5 ≤ n)
    (hprimes : ∀ p : ℕ, p.Prime → Odd p → p ≤ n → p ∣ M)
    (hq : q.Prime) (hnq : n < q) (hqM : ¬ q ∣ M) :
    Even (∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) *
      ((_root_.Polynomial.cyclotomic d ℤ).coeff n +
        (_root_.Polynomial.cyclotomic (d * q) ℤ).coeff n)) :=
  _root_.A086811Review.cyclotomic_weighted_numerator_even_of_prime_cover
    M n q hM hn hprimes hq hnq hqM

theorem MathFleetW03Guard.cyclotomic_average_is_int_of_prime_cover (M n q : ℕ) (hM : 0 < M) (hn : 5 ≤ n)
    (hprimes : ∀ p : ℕ, p.Prime → Odd p → p ≤ n → p ∣ M)
    (hq : q.Prime) (hnq : n < q) (hqM : ¬ q ∣ M) :
    ∃ z : ℤ, (M : ℚ) * ∑ d ∈ M.divisors,
      ((_root_.Polynomial.cyclotomic d ℚ).coeff n +
        (_root_.Polynomial.cyclotomic (d * q) ℚ).coeff n) /
          (2 * (d : ℚ)) = (z : ℚ) :=
  _root_.A086811Review.cyclotomic_average_is_int_of_prime_cover
    M n q hM hn hprimes hq hnq hqM
