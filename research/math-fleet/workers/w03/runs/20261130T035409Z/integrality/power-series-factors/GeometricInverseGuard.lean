example (U : (_root_.PowerSeries ℤ)ˣ) (e n k : ℕ)
    (he : 0 < e)
    (hu : (U : _root_.PowerSeries ℤ) = 1 - _root_.PowerSeries.X ^ e)
    (hk : k ≤ n) :
    _root_.PowerSeries.coeff k
        ((U⁻¹ : (_root_.PowerSeries ℤ)ˣ) : _root_.PowerSeries ℤ) =
      (∑ j : _root_.Fin (n + 1),
        _root_.Polynomial.monomial (e * (j : ℕ)) (1 : ℤ)).coeff k :=
  _root_.A086811Review.coeff_unit_inverse_eq_finite_geometric U e n k he hu hk
