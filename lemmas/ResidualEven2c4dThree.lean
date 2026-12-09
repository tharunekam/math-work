import ResidualEven2c4dSupply
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.ModEq

/-!
# The supplier of three at an even binary exponent

The multiplicative induction which extracts a prime congruent to two modulo three
is due to session 6070, in `ResidualOddExponentSieve6070.lean`.
-/

namespace ResidualEven2c4d

private theorem prime_two_mod_three {n : ℕ} (h : n % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p, hp, dvd_refl _, h⟩
  | mul x y ihx ihy =>
    by_cases hx : x % 3 = 2
    · obtain ⟨p, hp, hd, hm⟩ := ihx hx
      exact ⟨p, hp, dvd_mul_of_dvd_left hd y, hm⟩
    have hy : y % 3 = 2 := by
      by_contra hn
      rw [Nat.mul_mod] at h
      rcases (show x % 3 = 0 ∨ x % 3 = 1 by omega) with h₁ | h₁ <;>
        rcases (show y % 3 = 0 ∨ y % 3 = 1 by omega) with h₂ | h₂ <;>
        simp [h₁, h₂] at h
    obtain ⟨p, hp, hd, hm⟩ := ihy hy
    exact ⟨p, hp, dvd_mul_of_dvd_right hd x, hm⟩

private theorem even_component_two_mod_three {a : ℕ} (ha : Even a) :
    (2^a+1) % 3 = 2 := by
  obtain ⟨k, hk⟩ := ha
  have e : a = 2*k := by omega
  have step : Nat.ModEq 3 (2^2) 1 := by decide
  have h : Nat.ModEq 3 (2^a) 1 := by
    simpa only [e, pow_mul, one_pow] using step.pow k
  change 2^a % 3 = 1 % 3 at h
  omega

variable {a q b j : ℕ} {S : Finset ℕ}

/-- At an even exponent, the unique successor divisible by three belongs to a
prime factor of the binary component. Its successor is not divisible by nine. -/
theorem Balance.three_supplier_structure (B : Balance a q b j S) (ha : Even a) (hq : q ≠ 3) :
    ∃ p ∈ S, p ∣ 2^a+1 ∧ 3 ∣ 1+p ∧ ¬ 9 ∣ 1+p ∧ 3 ∈ S ∧
      ∀ t ∈ S, 3 ∣ 1+t → t = p := by
  obtain ⟨p, prime, divides, residue⟩ := prime_two_mod_three (even_component_two_mod_three ha)
  have supported := B.component_mem prime divides
  have gives : 3 ∣ 1+p := by omega
  have three := B.successor supported Nat.prime_three (by decide) hq gives
  refine ⟨p, supported, divides, gives, ?_, three, ?_⟩
  · exact B.no_successor_square supported Nat.prime_three (by decide) hq
  · intro t ht h
    exact B.unique_supplier ht supported Nat.prime_three (by decide) hq h gives

/-- Exactly one supported prime has successor divisible by three. -/
theorem Balance.existsUnique_three_supplier (B : Balance a q b j S) (ha : Even a) (hq : q ≠ 3) :
    ∃! p, p ∈ S ∧ 3 ∣ 1+p := by
  obtain ⟨p, hp, _, h, _, _, unique⟩ := B.three_supplier_structure ha hq
  exact ⟨p, ⟨hp, h⟩, fun t ht => unique t ht.1 ht.2⟩

end ResidualEven2c4d

#print axioms ResidualEven2c4d.Balance.three_supplier_structure
#print axioms ResidualEven2c4d.Balance.existsUnique_three_supplier
