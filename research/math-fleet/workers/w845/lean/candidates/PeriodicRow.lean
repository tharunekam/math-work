import OMAStatements.S_mo_151173

open PowerSeries OMA.S_mo_151173

namespace MathFleet.W845.Periodic

/-- Multiplying a periodically signed row by its denominator leaves its first block. -/
theorem periodic_row (k r : ℕ) (hk : 0 < k) (u : ℕ → ℤ) (hr : 0 < r) :
    signedFactor k (fun j => u (j % r)) * (1 - X ^ (k * r)) =
      PowerSeries.mk (fun m => if m < k * r ∧ k ∣ m then u (m / k) else 0) := by
  let F := signedFactor k (fun j => u (j % r))
  have periodic (m : ℕ) : coeff (m + k * r) F = coeff m F := by
    simp only [F, signedFactor, coeff_mk]
    have hd : k ∣ m ↔ k ∣ m + k*r := Nat.dvd_add_iff_left (Nat.dvd_mul_right k r)
    by_cases hm : k ∣ m
    · simp only [if_pos hm, if_pos (hd.mp hm), Nat.add_mul_div_left m r hk, Nat.add_mod_right]
    · simp only [if_neg hm, if_neg (mt hd.mpr hm)]
  apply PowerSeries.ext
  intro m
  change coeff m (F * (1 - X ^ (k * r))) = _
  rw [mul_comm F, sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_mk]
  by_cases h : m < k * r
  · rw [if_neg (Nat.not_le.mpr h), sub_zero]
    have hdiv : m / k < r := (Nat.div_lt_iff_lt_mul hk).2 (by simpa [Nat.mul_comm] using h)
    simp only [F, signedFactor, coeff_mk, h, true_and, Nat.mod_eq_of_lt hdiv]
  · have hle : k * r ≤ m := Nat.le_of_not_gt h
    rw [if_pos hle, if_neg (fun hboth => h hboth.1)]
    have he := periodic (m - k * r)
    rw [Nat.sub_add_cancel hle] at he
    exact sub_eq_zero.mpr he

end MathFleet.W845.Periodic