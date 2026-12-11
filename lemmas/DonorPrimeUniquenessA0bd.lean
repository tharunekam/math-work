import DonorDivisorA0bd
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
An exceptional prime can occur at only one prime index in the donor branch.

Session: sess-20261211-2244-a0bd.
The original donor balance and its three-adic obstruction are due to
sess-20261209-0445-5f75, with the source attribution preserved in
DonorBalance5f75. The divisor dichotomy is in DonorDivisorA0bd.

The arithmetic step below uses the multiplicative order of 4 modulo a common
divisor of 2^m+1 and 2^n+1. Its order divides both m and n. For coprime indices
the order is one, so the common divisor divides 3. No field or unit assumption
is required for this step.
-/

namespace DonorPrimeUniquenessA0bd

private theorem four_pow_eq_one_of_dvd {q n : ℕ} (h : q ∣ 2 ^ n + 1) :
    (4 : ZMod q) ^ n = 1 := by
  have hsum : (2 : ZMod q) ^ n + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff (2 ^ n + 1) q).mpr h
  have hpow : (2 : ZMod q) ^ n = -1 := by
    calc
      (2 : ZMod q) ^ n = ((2 : ZMod q) ^ n + 1) - 1 := by ring
      _ = -1 := by rw [hsum]; simp
  calc
    (4 : ZMod q) ^ n = ((2 : ZMod q) ^ 2) ^ n := by norm_num
    _ = ((2 : ZMod q) ^ n) ^ 2 := pow_right_comm (2 : ZMod q) 2 n
    _ = 1 := by rw [hpow]; norm_num

/-- A common divisor of the two binary sums at coprime indices divides three. -/
theorem common_divisor_dvd_three {q m n : ℕ} (hcop : m.Coprime n)
    (hm : q ∣ 2 ^ m + 1) (hn : q ∣ 2 ^ n + 1) : q ∣ 3 := by
  have hom : orderOf (4 : ZMod q) ∣ m :=
    orderOf_dvd_of_pow_eq_one (four_pow_eq_one_of_dvd hm)
  have hon : orderOf (4 : ZMod q) ∣ n :=
    orderOf_dvd_of_pow_eq_one (four_pow_eq_one_of_dvd hn)
  have ho : orderOf (4 : ZMod q) ∣ 1 := by
    simpa only [hcop.gcd_eq_one] using Nat.dvd_gcd hom hon
  have hfour : (4 : ZMod q) = 1 :=
    orderOf_eq_one_iff.mp (Nat.dvd_one.mp ho)
  have hthree : (3 : ZMod q) = 0 := by
    calc
      (3 : ZMod q) = 4 - 1 := by ring
      _ = 0 := by rw [hfour]; simp
  exact (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa only [Nat.cast_ofNat] using hthree)

/-- A prime other than three cannot divide binary sums at distinct prime indices. -/
theorem prime_indices_eq {q p r : ℕ} (hq : q.Prime) (hne : q ≠ 3)
    (hp : p.Prime) (hr : r.Prime) (hqp : q ∣ 2 ^ p + 1)
    (hqr : q ∣ 2 ^ r + 1) : p = r := by
  by_contra hpr
  have hcop : p.Coprime r := (Nat.coprime_primes hp hr).mpr hpr
  have hqthree : q ∣ 3 := common_divisor_dvd_three hcop hqp hqr
  exact hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hqthree)

/-- Under the original donor balance, any two prime divisors of the odd exponent
that are five modulo six coincide. The finite support remains unrestricted. -/
theorem exceptional_prime_divisor_unique {a q j b p r : ℕ} (S : Finset ℕ)
    (ha : Odd a) (hq : q.Prime) (hne : q ≠ 3)
    (pr : ∀ s ∈ S, s.Prime)
    (bal : (2 ^ a + 1) * (∏ s ∈ S, (1 + s)) =
      2 ^ b * q ^ j * (∏ s ∈ S, s))
    (hp : p.Prime) (hpa : p ∣ a) (hpmod : p % 6 = 5)
    (hr : r.Prime) (hra : r ∣ a) (hrmod : r % 6 = 5) : p = r := by
  have hqp : q ∣ 2 ^ p + 1 := by
    rcases DonorDivisorA0bd.divisor_dichotomy S ha hq hne pr bal p hpa with h | h
    · omega
    · exact h.2.2
  have hqr : q ∣ 2 ^ r + 1 := by
    rcases DonorDivisorA0bd.divisor_dichotomy S ha hq hne pr bal r hra with h | h
    · omega
    · exact h.2.2
  exact prime_indices_eq hq hne hp hr hqp hqr

end DonorPrimeUniquenessA0bd
