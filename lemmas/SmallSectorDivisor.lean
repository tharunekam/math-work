import Init

/-! Every seed in a small cyclotomic sector has an odd successor outside 53.
This module proves the Euclidean obstruction for a general base and exponent. -/

namespace SmallSectorDivisor

/-- Clear a power of a unit using `width * base^stride ≡ 1` modulo `p`. -/
theorem reduce_sum {base width stride e p : Nat} (constant : Nat)
    (hp : 1 < p) (form : width * base^stride = p+1) :
    (width^(e/stride) * (base^e + constant)) % p =
      (base^(e%stride) + width^(e/stride)*constant) % p := by
  have split : base^e = base^(e%stride) * (base^stride)^(e/stride) := by
    conv => lhs; rw [← Nat.mod_add_div e stride]
    rw [Nat.pow_add, Nat.pow_mul]
  have product : width^(e/stride) * base^e = (p+1)^(e/stride)*base^(e%stride) := by
    rw [split, ← form, Nat.mul_pow]
    ac_rfl
  have unit : (p+1)%p = 1 := by
    calc
      _ = (p%p+1)%p := (Nat.mod_add_mod p p 1).symm
      _ = 1 := by rw [Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt hp]
  have power : (p+1)^(e/stride)%p = 1 := by
    rw [Nat.pow_mod, unit, Nat.one_pow, Nat.mod_eq_of_lt hp]
  have remainder : ((p+1)^(e/stride)*base^(e%stride))%p = base^(e%stride)%p := by
    rw [Nat.mul_mod, power, Nat.one_mul, Nat.mod_mod]
  rw [Nat.mul_add, product, ← Nat.mod_add_mod, remainder, Nat.mod_add_mod]

/-- A number of the form `2*C^j-1` cannot divide `C^e+1` while `2^e<C`. -/
theorem excludes {C j e : Nat} (large : 3 ≤ C) (positive : 1 ≤ j)
    (bound : 2^e < C) : ¬ (2*C^j-1) ∣ C^e+1 := by
  have base_le : C ≤ C^j := by
    simpa only [Nat.pow_one] using
      (Nat.pow_le_pow_right (n := C) (i := 1) (by omega) positive)
  have remainder_lt : C^(e%j) < C^j :=
    Nat.pow_lt_pow_right (by omega) (Nat.mod_lt _ positive)
  have quotient_le : 2^(e/j) ≤ 2^e :=
    Nat.pow_le_pow_right (by decide) (Nat.div_le_self e j)
  have small : C^(e%j) + 2^(e/j)*1 < 2*C^j-1 := by omega
  have nonzero : 0 < 2^(e/j) := Nat.pow_pos (by decide)
  intro h
  have reduce := reduce_sum (e := e) (p := 2*C^j-1) 1
    (by omega) (show 2*C^j = 2*C^j-1+1 by omega)
  have zero := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd h (2^(e/j)))
  rw [reduce, Nat.mod_eq_of_lt small] at zero
  omega

/-- The obstruction applied to the exponent of an odd multiplier sector. -/
theorem small_sector {C j d : Nat} (large : 3 ≤ C) (positive : 1 ≤ j)
    (bound : 2^(4*d) < C) : ¬ (2*C^j-1) ∣ C^(4*d)+1 :=
  excludes large positive bound

end SmallSectorDivisor
