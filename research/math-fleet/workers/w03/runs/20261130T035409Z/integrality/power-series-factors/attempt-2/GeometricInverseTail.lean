/-!
Low coefficients of the inverse of an integral power-series unit with value
`1 - X^e`. Append after `import Mathlib` in the next, separately reviewed batch.
Project: tharunekam/open-math-agents only.
This is an authored candidate, not an independent review or a kernel result.
-/

open scoped BigOperators

namespace A086811Review

/-- Through degree `n`, the inverse of a unit with value `1 - X^e`, for
positive `e`, agrees with the finite geometric polynomial of `n+1` terms. -/
theorem coeff_unit_inverse_eq_finite_geometric
    (U : (PowerSeries ℤ)ˣ) (e n k : ℕ)
    (he : 0 < e)
    (hu : (U : PowerSeries ℤ) = 1 - PowerSeries.X ^ e)
    (hk : k ≤ n) :
    PowerSeries.coeff k ((U⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      (∑ j : Fin (n + 1),
        Polynomial.monomial (e * (j : ℕ)) (1 : ℤ)).coeff k := by
  classical
  let A : PowerSeries ℤ := (U⁻¹ : (PowerSeries ℤ)ˣ)
  let S : PowerSeries ℤ :=
    ∑ j ∈ Finset.range (n + 1), (PowerSeries.X ^ e) ^ j
  have hUA : (U : PowerSeries ℤ) * A = 1 := U.val_inv
  have hgeom :
      (1 - PowerSeries.X ^ e) * S =
        1 - PowerSeries.X ^ (e * (n + 1)) := by
    simpa only [S, pow_mul] using
      (mul_neg_geom_sum (PowerSeries.X ^ e : PowerSeries ℤ) (n + 1))
  have hS : S = A - PowerSeries.X ^ (e * (n + 1)) * A := by
    calc
      S = S * ((U : PowerSeries ℤ) * A) := by rw [hUA, mul_one]
      _ = ((U : PowerSeries ℤ) * S) * A := by ac_rfl
      _ = ((1 - PowerSeries.X ^ e) * S) * A := by rw [hu]
      _ = (1 - PowerSeries.X ^ (e * (n + 1))) * A :=
        congrArg (fun f : PowerSeries ℤ => f * A) hgeom
      _ = A - PowerSeries.X ^ (e * (n + 1)) * A := by
        rw [sub_mul, one_mul]
  have he1 : 1 ≤ e := by omega
  have hlarge : n + 1 ≤ e * (n + 1) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (n + 1) he1
  have hshift : ¬ e * (n + 1) ≤ k := by omega
  have hvanish :
      PowerSeries.coeff k (PowerSeries.X ^ (e * (n + 1)) * A) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul', if_neg hshift]
  have hcoeff : PowerSeries.coeff k S = PowerSeries.coeff k A := by
    rw [hS, map_sub, hvanish, sub_zero]
  have hpoly : PowerSeries.coeff k S =
      (∑ j : Fin (n + 1),
        Polynomial.monomial (e * (j : ℕ)) (1 : ℤ)).coeff k := by
    dsimp only [S]
    rw [← Fin.sum_univ_eq_sum_range
      (fun j : ℕ => (PowerSeries.X ^ e : PowerSeries ℤ) ^ j) (n + 1)]
    change (PowerSeries.coeff k)
        (∑ j : Fin (n + 1), (PowerSeries.X ^ e) ^ (j : ℕ)) =
      (Polynomial.lcoeff ℤ k)
        (∑ j : Fin (n + 1), Polynomial.monomial (e * (j : ℕ)) (1 : ℤ))
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    change PowerSeries.coeff k ((PowerSeries.X ^ e) ^ (j : ℕ)) =
      (Polynomial.monomial (e * (j : ℕ)) (1 : ℤ)).coeff k
    rw [← pow_mul, PowerSeries.coeff_X_pow, Polynomial.coeff_monomial]
    simp only [eq_comm]
  change PowerSeries.coeff k A = _
  exact hcoeff.symm.trans hpoly

end A086811Review
