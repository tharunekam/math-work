import OMAStatements.S_mse_3336724
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.GCD.Basic

namespace MathFleet.W864

/-- A totient coprimality test removes the entire fourth power of the
parameter from the quartic Fermat exponent, for every invertible base. -/
theorem quartic_exponent_collapse (a N u t : ℕ) (ha : a.Coprime N)
    (ht : N.totient.Coprime t) :
    (a ^ ((u * t) ^ 4) ≡ 1 [MOD N]) ↔ (a ^ (u ^ 4) ≡ 1 [MOD N]) := by
  have castPow (m : ℕ) :
      (a ^ m ≡ 1 [MOD N]) ↔ (a : ZMod N) ^ m = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff (a ^ m) 1 N).symm
  have hd : orderOf (a : ZMod N) ∣ N.totient :=
    orderOf_dvd_iff_pow_eq_one.mpr ((castPow _).mp (Nat.ModEq.pow_totient ha))
  have cop : (orderOf (a : ZMod N)).Coprime (t ^ 4) :=
    (Nat.Coprime.of_dvd_left hd ht).pow_right 4
  rw [castPow, castPow, ← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one, mul_pow]
  constructor
  · intro hdprod
    first
    | exact cop.dvd_of_dvd_mul_right hdprod
    | exact cop.dvd_of_dvd_mul_left (by simpa only [Nat.mul_comm] using hdprod)
  · exact fun h => dvd_mul_of_dvd_left h _

end MathFleet.W864
