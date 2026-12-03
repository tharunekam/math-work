/-!
The three possible integral Möbius exponents have the finite coefficient
table used by the partition parity proof. Append after the reviewed unit,
geometric-inverse, and finite-coefficient sources. Native check is pending.
Project: tharunekam/open-math-agents only.
-/

open scoped BigOperators

namespace A086811Review

/-- Each exponent in {-1,0,1} gives precisely the bounded monomial factor
through degree n. The inverse case uses an actual power-series unit. -/
theorem oneSubPowUnit_zpow_coeff_eq_finite_factor
    (e n k : ℕ) (z : ℤ) (he : 0 < e) (hk : k ≤ n)
    (hz : z = -1 ∨ z = 0 ∨ z = 1) :
    PowerSeries.coeff k
        ((oneSubPowUnit e ^ z : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      (∑ j : Fin (n + 1), Polynomial.monomial (e * (j : ℕ))
        (_root_.OMA.Research.A086811.factorCoeff z (j : ℕ))).coeff k := by
  classical
  rcases hz with rfl | rfl | rfl
  · simpa only [zpow_neg_one,
      _root_.OMA.Research.A086811.factorCoeff_neg_one] using
      coeff_unit_inverse_eq_finite_geometric (oneSubPowUnit e) e n k he
        (oneSubPowUnit_coe_of_pos he) hk
  · rw [zpow_zero, Units.val_one,
      finite_monomial_factor_coeff e n k
        (_root_.OMA.Research.A086811.factorCoeff 0) he hk]
    by_cases hk0 : k = 0
    · subst k
      simp [_root_.OMA.Research.A086811.factorCoeff]
    · by_cases hdiv : e ∣ k
      · have hquot : 0 < k / e :=
          Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdiv) he
        simp [PowerSeries.coeff_one, hk0, hdiv,
          _root_.OMA.Research.A086811.factorCoeff, Nat.ne_of_gt hquot]
      · simp [PowerSeries.coeff_one, hk0, hdiv]
  · rw [zpow_one, oneSubPowUnit_coe_of_pos he,
      finite_monomial_factor_coeff e n k
        (_root_.OMA.Research.A086811.factorCoeff 1) he hk]
    by_cases hk0 : k = 0
    · subst k
      simp [map_sub, PowerSeries.coeff_X_pow, Nat.ne_of_gt he,
        Ne.symm (Nat.ne_of_gt he), _root_.OMA.Research.A086811.factorCoeff]
    · by_cases hke : k = e
      · subst k
        simp [map_sub, PowerSeries.coeff_X_pow, Nat.ne_of_gt he,
          Nat.div_self he, _root_.OMA.Research.A086811.factorCoeff]
      · by_cases hdiv : e ∣ k
        · have hquot : 0 < k / e :=
            Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdiv) he
          have hquot1 : k / e ≠ 1 := by
            intro h
            have hmul : e * (k / e) = k := Nat.mul_div_cancel' hdiv
            rw [h, mul_one] at hmul
            exact hke hmul.symm
          simp [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
            hk0, hke, hdiv, _root_.OMA.Research.A086811.factorCoeff,
            Nat.ne_of_gt hquot, hquot1]
        · simp [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
            hk0, hke, hdiv]

end A086811Review
