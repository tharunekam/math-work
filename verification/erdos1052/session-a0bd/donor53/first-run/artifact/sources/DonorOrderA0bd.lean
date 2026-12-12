import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum
import Init.Omega
import Mathlib.Tactic.Ring

/-
The order attached to an exceptional prime divisor of an odd donor exponent.

Session: sess-20261211-2244-a0bd.
This arithmetic lemma is independent of the finite donor support. Together
with DonorDivisorA0bd, DonorPrimeUniquenessA0bd, DonorMultiplicityA0bd, and
DonorCofactorA0bd, it identifies the unique possible prime divisor that is
five modulo six with half the order of 2 modulo the exceptional prime.
-/

namespace DonorOrderA0bd

/-- A prime other than three dividing the binary sum at an odd prime index
has multiplicative order exactly twice that index. The modulus cannot be two,
as follows from the divisibility hypothesis. -/
theorem order_eq_twice_prime {q p : ℕ} (hq : q.Prime) (hq3 : q ≠ 3)
    (hp : p.Prime) (hpodd : Odd p) (hqp : q ∣ 2 ^ p + 1) :
    orderOf (2 : ZMod q) = 2 * p := by
  have hp0 : p ≠ 0 := by
    have hpmod := Nat.odd_iff.mp hpodd
    omega
  have htwo_dvd_pow : 2 ∣ 2 ^ p := dvd_pow_self 2 hp0
  have hq2 : q ≠ 2 := by
    intro h
    subst q
    have hpowmod := Nat.mod_eq_zero_of_dvd htwo_dvd_pow
    have hsummod := Nat.mod_eq_zero_of_dvd hqp
    omega
  have hsum : (2 : ZMod q) ^ p + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff (2 ^ p + 1) q).mpr hqp
  have hpow : (2 : ZMod q) ^ p = -1 := by
    calc
      (2 : ZMod q) ^ p = ((2 : ZMod q) ^ p + 1) - 1 := by ring
      _ = -1 := by rw [hsum]; simp
  have htwo_ne_zero : (2 : ZMod q) ≠ 0 := by
    intro htwo
    have hd : q ∣ 2 :=
      (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa only [Nat.cast_ofNat] using htwo)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  have hneg_ne_one : (-1 : ZMod q) ≠ 1 := by
    intro h
    apply htwo_ne_zero
    calc
      (2 : ZMod q) = 1 + 1 := by norm_num
      _ = -1 + 1 := by rw [h]
      _ = 0 := neg_add_cancel 1
  have hnotp : (2 : ZMod q) ^ p ≠ 1 := by
    rw [hpow]
    exact hneg_ne_one
  have hnot2 : (2 : ZMod q) ^ 2 ≠ 1 := by
    intro h
    have hthree : (3 : ZMod q) = 0 := by
      calc
        (3 : ZMod q) = (2 : ZMod q) ^ 2 - 1 := by ring
        _ = 0 := by rw [h]; simp
    have hd : q ∣ 3 :=
      (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa only [Nat.cast_ofNat] using hthree)
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd)
  have hpow2p : (2 : ZMod q) ^ (2 * p) = 1 := by
    rw [Nat.mul_comm 2 p, pow_mul, hpow]
    norm_num
  apply orderOf_eq_of_pow_and_pow_div_prime
    (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hp.pos) hpow2p
  intro r hr hrd
  rcases hr.dvd_mul.mp hrd with hr2 | hrp
  · have heq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2
    subst r
    simpa only [Nat.mul_div_cancel_left p (by decide : 0 < (2 : ℕ))] using hnotp
  · have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
    subst r
    simpa only [Nat.mul_div_cancel 2 hp.pos] using hnot2

end DonorOrderA0bd
