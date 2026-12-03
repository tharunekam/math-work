example {ι : Type*} [_root_.DecidableEq ι]
    (s : _root_.Finset ι) (n : ℕ)
    (f : ι → _root_.PowerSeries ℤ) (g : ι → _root_.Polynomial ℤ)
    (hfactor : ∀ i ∈ s, ∀ k ≤ n, _root_.PowerSeries.coeff k (f i) = (g i).coeff k) :
    ∀ k ≤ n, _root_.PowerSeries.coeff k (∏ i ∈ s, f i) = (∏ i ∈ s, g i).coeff k :=
  _root_.A086811Review.powerSeries_product_coefficients_eq s n f g hfactor

example (e n k : ℕ) (c : ℕ → ℤ) (he : 0 < e) (hk : k ≤ n) :
    (∑ j : _root_.Fin (n + 1),
      _root_.Polynomial.monomial (e * (j : ℕ)) (c j)).coeff k =
      if e ∣ k then c (k / e) else 0 :=
  _root_.A086811Review.finite_monomial_factor_coeff e n k c he hk
