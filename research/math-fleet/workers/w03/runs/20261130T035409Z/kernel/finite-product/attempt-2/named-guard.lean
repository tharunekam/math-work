theorem MathFleetW03Guard.coeff_prod_finite_monomial_sum {ι : Type*} [_root_.Fintype ι] [_root_.DecidableEq ι]
    (K n : ℕ) (w : ι → ℕ) (c : ι → _root_.Fin (K + 1) → ℤ) :
    (∏ i : ι, ∑ k : _root_.Fin (K + 1),
      _root_.Polynomial.monomial (w i * (k : ℕ)) (c i k)).coeff n =
    ∑ m : ι → _root_.Fin (K + 1),
      if (∑ i : ι, w i * (m i : ℕ)) = n then ∏ i : ι, c i (m i) else 0 :=
  _root_.A086811Review.coeff_prod_finite_monomial_sum K n w c

theorem MathFleetW03Guard.coeff_symmetrized_finite_product {ι : Type*} [_root_.Fintype ι] [_root_.DecidableEq ι]
    (K n : ℕ) (w : ι → ℕ) (c₁ c₂ : ι → _root_.Fin (K + 1) → ℤ) :
    ((∏ i : ι, ∑ k : _root_.Fin (K + 1),
        _root_.Polynomial.monomial (w i * (k : ℕ)) (c₁ i k)) +
      (∏ i : ι, ∑ k : _root_.Fin (K + 1),
        _root_.Polynomial.monomial (w i * (k : ℕ)) (c₂ i k))).coeff n =
    ∑ m : ι → _root_.Fin (K + 1),
      if (∑ i : ι, w i * (m i : ℕ)) = n then
        (∏ i : ι, c₁ i (m i)) + (∏ i : ι, c₂ i (m i)) else 0 :=
  _root_.A086811Review.coeff_symmetrized_finite_product K n w c₁ c₂

theorem MathFleetW03Guard.symmetrizedContribution_filter_pos {ι : Type*}
    (J : _root_.Finset ι) (ν : ι → ℤ) (m : ι → ℕ) :
    _root_.OMA.Research.A086811.symmetrizedContribution J ν m =
      _root_.OMA.Research.A086811.symmetrizedContribution
        (J.filter (fun i => 0 < m i)) ν m :=
  _root_.A086811Review.symmetrizedContribution_filter_pos J ν m

theorem MathFleetW03Guard.indexed_partition_contribution_weighted_sum_even {ι : Type*}
    (M n : ℕ) (J : _root_.Finset ι) (w m : ι → ℕ)
    (hM : 0 < M)
    (hweights : ∀ i ∈ J, 0 < w i)
    (hsum : (∑ i ∈ J, w i * m i) = n)
    (hn : 5 ≤ n)
    (hprimes : ∀ p : ℕ, p.Prime → Odd p → p ≤ n → p ∣ M) :
    Even (∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) *
      _root_.OMA.Research.A086811.symmetrizedContribution J
        (fun i => if w i ∣ d then
          _root_.ArithmeticFunction.moebius (d / w i) else (0 : ℤ)) m) :=
  _root_.A086811Review.indexed_partition_contribution_weighted_sum_even
    M n J w m hM hweights hsum hn hprimes

theorem MathFleetW03Guard.finite_product_coefficient_weighted_sum_even (M n : ℕ)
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

theorem MathFleetW03Guard.normalizedCyclotomicUnit_eq_moebius_product (d : ℕ) (hd : 0 < d) :
    _root_.A086811Review.normalizedCyclotomicUnit d =
      ∏ e ∈ d.divisors,
        _root_.A086811Review.oneSubPowUnit e ^ ArithmeticFunction.moebius (d / e) :=
  _root_.A086811Review.normalizedCyclotomicUnit_eq_moebius_product d hd

theorem MathFleetW03Guard.normalizedCyclotomic_series_eq_moebius_product (d : ℕ) (hd : 0 < d) :
    (_root_.A086811Review.normalizedCyclotomic d : PowerSeries ℤ) =
      ∏ e ∈ d.divisors,
        (((_root_.A086811Review.oneSubPowUnit e ^ ArithmeticFunction.moebius (d / e)) :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) :=
  _root_.A086811Review.normalizedCyclotomic_series_eq_moebius_product d hd

theorem MathFleetW03Guard.normalizedCyclotomicUnit_coeff_eq (d n : ℕ) (hn : 2 ≤ n) :
    PowerSeries.coeff n
        (_root_.A086811Review.normalizedCyclotomicUnit d : PowerSeries ℤ) =
      (Polynomial.cyclotomic d ℤ).coeff n :=
  _root_.A086811Review.normalizedCyclotomicUnit_coeff_eq d n hn

theorem MathFleetW03Guard.oneSubPowUnit_coe_of_pos (e : ℕ) (he : 0 < e) :
    (_root_.A086811Review.oneSubPowUnit e : PowerSeries ℤ) =
      1 - PowerSeries.X ^ e :=
  _root_.A086811Review.oneSubPowUnit_coe_of_pos he
