example (e n k : ℕ) (z : ℤ) (he : 0 < e) (hk : k ≤ n)
    (hz : z = -1 ∨ z = 0 ∨ z = 1) :
    _root_.PowerSeries.coeff k
        ((_root_.A086811Review.oneSubPowUnit e ^ z :
          (_root_.PowerSeries ℤ)ˣ) : _root_.PowerSeries ℤ) =
      (∑ j : _root_.Fin (n + 1), _root_.Polynomial.monomial (e * (j : ℕ))
        (_root_.OMA.Research.A086811.factorCoeff z (j : ℕ))).coeff k :=
  _root_.A086811Review.oneSubPowUnit_zpow_coeff_eq_finite_factor e n k z he hk hz
