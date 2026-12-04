import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-!
Structural facts and checked obstructions for the full Erdős 1052 research task.
These statements do not assert finiteness of unitary perfect numbers.
-/

namespace MathFleet.W36.Global

/-- A nontrivial odd divisor of `p - 1` cannot divide `p^e + 1`.
The congruence formulation avoids truncated subtraction and covers every exponent. -/
theorem not_dvd_pow_add_one_of_mod_eq_one {p q e : ℕ}
    (hq : 2 < q) (hp : p % q = 1) : ¬q ∣ p ^ e + 1 := by
  intro h
  have hmod : (p ^ e + 1) % q = 2 := by
    rw [Nat.add_mod, Nat.pow_mod, hp]
    simp only [one_pow]
    rw [Nat.mod_eq_of_lt (by omega : 1 < q)]
    exact Nat.mod_eq_of_lt hq
  have hz := Nat.mod_eq_zero_of_dvd h
  omega

/-- The binary valuation of an odd square plus one is exactly one.
Increasing a component's exponent to an even number can reduce its binary charge. -/
theorem padicValNat_two_sq_add_one {p : ℕ} (hp : Odd p) :
    padicValNat 2 (p ^ 2 + 1) = 1 := by
  obtain ⟨k, rfl⟩ := hp
  have heq : (2 * k + 1) ^ 2 + 1 = 2 * (2 * k ^ 2 + 2 * k + 1) := by ring
  rw [heq, padicValNat_base_mul (by decide : 1 < 2) (by omega)]
  have hodd : ¬2 ∣ 2 * k ^ 2 + 2 * k + 1 := by omega
  rw [padicValNat.eq_zero_of_not_dvd hodd]

/-- The same valuation is independent of the size of any even exponent. -/
theorem padicValNat_two_even_pow_add_one {p e : ℕ} (hp : Odd p) (he : Even e) :
    padicValNat 2 (p ^ e + 1) = 1 := by
  obtain ⟨k, hk⟩ := he
  have hpow : p ^ e = (p ^ k) ^ 2 := by rw [hk, pow_add, pow_two]
  rw [hpow]
  exact padicValNat_two_sq_add_one hp.pow

/-- A sound replacement for monotone exponent closure: odd multiples preserve
all successor divisors, unlike arbitrary increases of the exponent. -/
theorem successor_dvd_of_odd_multiplier (p e t : ℕ) (ht : Odd t) :
    p ^ e + 1 ∣ p ^ (e * t) + 1 := by
  simpa only [pow_mul, one_pow] using ht.nat_add_dvd_pow_add_pow (p ^ e) 1

/-- Merely preserving parity while increasing an exponent does not preserve
the odd-prime support of the successor. -/
theorem successor_dvd_not_preserved_by_even_increment :
    5 ∣ (3 : ℕ) ^ 2 + 1 ∧ ¬5 ∣ (3 : ℕ) ^ 4 + 1 := by norm_num

/-- A tiny exact obstruction to treating successor valuation as monotone in the exponent. -/
theorem successor_binary_charge_not_monotone :
    ¬Monotone (fun e : ℕ => padicValNat 2 (7 ^ e + 1)) := by
  intro h
  have hle := h (by decide : (1 : ℕ) ≤ 2)
  have hsmall : padicValNat 2 (7 ^ 1 + 1) = 3 := by
    change padicValNat 2 (2 ^ 3) = 3
    exact padicValNat_base_pow (by decide : 1 < 2) 3
  have hlarge : padicValNat 2 (7 ^ 2 + 1) = 1 :=
    padicValNat_two_sq_add_one (by decide : Odd 7)
  dsimp only at hle
  rw [hsmall, hlarge] at hle
  omega

end MathFleet.W36.Global

#print axioms MathFleet.W36.Global.not_dvd_pow_add_one_of_mod_eq_one
#print axioms MathFleet.W36.Global.padicValNat_two_sq_add_one
#print axioms MathFleet.W36.Global.padicValNat_two_even_pow_add_one
#print axioms MathFleet.W36.Global.successor_dvd_of_odd_multiplier
#print axioms MathFleet.W36.Global.successor_dvd_not_preserved_by_even_increment
#print axioms MathFleet.W36.Global.successor_binary_charge_not_monotone
