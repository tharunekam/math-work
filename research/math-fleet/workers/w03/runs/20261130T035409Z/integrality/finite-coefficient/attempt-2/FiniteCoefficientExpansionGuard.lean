example {ι : Type*} [_root_.Fintype ι] [_root_.DecidableEq ι]
    (K n : ℕ) (w : ι → ℕ) (c : ι → _root_.Fin (K + 1) → ℤ) :
    (∏ i : ι, ∑ k : _root_.Fin (K + 1),
      _root_.Polynomial.monomial (w i * (k : ℕ)) (c i k)).coeff n =
    ∑ m : ι → _root_.Fin (K + 1),
      if (∑ i : ι, w i * (m i : ℕ)) = n then ∏ i : ι, c i (m i) else 0 :=
  _root_.A086811Review.coeff_prod_finite_monomial_sum K n w c

example {ι : Type*} [_root_.Fintype ι] [_root_.DecidableEq ι]
    (K n : ℕ) (w : ι → ℕ) (c₁ c₂ : ι → _root_.Fin (K + 1) → ℤ) :
    ((∏ i : ι, ∑ k : _root_.Fin (K + 1),
        _root_.Polynomial.monomial (w i * (k : ℕ)) (c₁ i k)) +
      (∏ i : ι, ∑ k : _root_.Fin (K + 1),
        _root_.Polynomial.monomial (w i * (k : ℕ)) (c₂ i k))).coeff n =
    ∑ m : ι → _root_.Fin (K + 1),
      if (∑ i : ι, w i * (m i : ℕ)) = n then
        (∏ i : ι, c₁ i (m i)) + (∏ i : ι, c₂ i (m i)) else 0 :=
  _root_.A086811Review.coeff_symmetrized_finite_product K n w c₁ c₂
