import OMAStatements.S_oeis_a401119
import Mathlib

/- Cyclic base-four exponent arithmetic for classifying candidate orbits of
oeis-a401119, registered by @max-otc. -/

namespace MathFleet.W23.A401119

theorem four_power_period (m : ℕ) : Nat.ModEq (4 ^ m - 1) (4 ^ m) 1 := by
  have hp : 0 < (4 : ℕ) ^ m := by positivity
  exact Nat.modEq_sub (by omega)

theorem four_power_mod_index (m i : ℕ) : Nat.ModEq (4 ^ m - 1) (4 ^ i) (4 ^ (i % m)) := by
  have hp : Nat.ModEq (4 ^ m - 1) (4 ^ (m * (i / m))) 1 := by
    simpa only [pow_mul, one_pow] using (four_power_period m).pow (i / m)
  have hs : (4 : ℕ) ^ i = 4 ^ (i % m) * 4 ^ (m * (i / m)) := by
    rw [← pow_add, Nat.mod_add_div]
  rw [hs]
  simpa only [mul_one] using hp.mul_left (4 ^ (i % m))

theorem four_power_cast_mod_index (m i : ℕ) :
    (4 : ZMod (4 ^ m - 1)) ^ (i % m) = (4 : ZMod (4 ^ m - 1)) ^ i := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (four_power_mod_index m i).symm

theorem four_index_cast_mod (m i : ℕ) : ((i % m : ℕ) : ZMod m) = (i : ZMod m) :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq _ _)

theorem four_index_unit_small_ne_zero {m a d : ℕ} (ha : Nat.Coprime a m)
    (hd : 0 < d) (hdm : d < m) : (d : ZMod m) * (a : ZMod m) ≠ 0 := by
  intro h
  have hi := ZMod.coe_mul_inv_eq_one a ha
  have hz : (d : ZMod m) = 0 := by
    calc
      (d : ZMod m) = (d : ZMod m) * ((a : ZMod m) * (a : ZMod m)⁻¹) := by rw [hi, mul_one]
      _ = 0 := by rw [← mul_assoc, h, zero_mul]
  exact (Nat.not_le_of_lt hdm) (Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff _ _).mp hz))

end MathFleet.W23.A401119
