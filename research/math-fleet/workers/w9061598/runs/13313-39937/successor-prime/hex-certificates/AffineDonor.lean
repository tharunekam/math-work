import Mathlib.NumberTheory.LegendreSymbol.Basic

namespace E1052.AffineDonor

/-- A prime which is three modulo four cannot divide a power-plus-one of
the multiplicative inverse of a square. -/
theorem square_complement {q d r : ℕ} (hq : q.Prime) (hfour : q % 4 = 3)
    (relation : d ^ 2 * r = q + 1) (e : ℕ) : ¬ q ∣ r ^ e + 1 := by
  letI : Fact q.Prime := ⟨hq⟩
  intro hd
  have base : (d : ZMod q) ^ 2 * (r : ZMod q) = 1 := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
      ZMod.natCast_self, zero_add] using congrArg (fun n : ℕ => (n : ZMod q)) relation
  have hz : (r : ZMod q) ^ e + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff (r ^ e + 1) q).2 hd
  have neg : (r : ZMod q) ^ e = -1 := by
    calc
      (r : ZMod q) ^ e = ((r : ZMod q) ^ e + 1) - 1 := by simp
      _ = -1 := by rw [hz, zero_sub]
  have hprod : ((d : ZMod q) ^ e) ^ 2 * (r : ZMod q) ^ e = 1 := by
    calc
      ((d : ZMod q) ^ e) ^ 2 * (r : ZMod q) ^ e =
          ((d : ZMod q) ^ 2 * (r : ZMod q)) ^ e := by
        rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm e 2]
      _ = 1 := by rw [base, one_pow]
  rw [neg, mul_neg_one] at hprod
  have square : ((d : ZMod q) ^ e) ^ 2 = -1 := by
    simpa only [neg_neg] using congrArg (fun z : ZMod q => -z) hprod
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one square hfour

/-- In particular a small direct child of slope four must have another donor,
even when the exponent on the residual repeated prime is unrestricted. -/
theorem four_times_residual {q r : ℕ} (hq : q.Prime) (relation : 4 * r = q + 1)
    (e : ℕ) : ¬ q ∣ r ^ e + 1 :=
  square_complement (d := 2) hq (by omega) (by simpa using relation) e

end E1052.AffineDonor
