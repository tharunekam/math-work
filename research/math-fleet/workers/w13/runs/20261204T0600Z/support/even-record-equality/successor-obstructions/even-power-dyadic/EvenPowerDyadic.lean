module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.ZMod.Basic

/-! Draft, not compiled. Elementary dyadic disjointness and weighted
divisor-count transfer. No primitive-divisor existence assertion. -/
@[expose] public section
namespace W13EvenPower

/-- A divisor shared by two distinct plus factors divides two. -/
theorem common_plus_factor_dvd_two {x q i j : ℕ} (hij : i < j)
    (hi : q ∣ x ^ (2 ^ i) + 1) (hj : q ∣ x ^ (2 ^ j) + 1) :
    q ∣ 2 := by
  have hi0 : (x : ZMod q) ^ (2 ^ i) + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff (x ^ (2 ^ i) + 1) q).2 hi
  have hj0 : (x : ZMod q) ^ (2 ^ j) + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff (x ^ (2 ^ j) + 1) q).2 hj
  have hxneg : (x : ZMod q) ^ (2 ^ i) = -1 := by
    calc
      (x : ZMod q) ^ (2 ^ i) = ((x : ZMod q) ^ (2 ^ i) + 1) - 1 := by ring
      _ = -1 := by rw [hi0]; simp
  obtain ⟨k, hk⟩ : ∃ k : ℕ, j = i + 1 + k :=
    ⟨j-i-1, by omega⟩
  have hexp : (2 : ℕ)^j = 2^i * 2 * 2^k := by
    rw [hk, pow_add, pow_succ]
  have hpow : (x : ZMod q) ^ (2 ^ j) = 1 := by
    rw [hexp, pow_mul, pow_mul, hxneg]
    norm_num
  have htwo : (2 : ZMod q) = 0 := by simpa [hpow, one_add_one_eq_two] using hj0
  exact (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using htwo)

/-- The exact power of two multiplies, rather than replaces, the lower
bound coming from distinct primes in the odd part. -/
theorem weighted_divisor_lower {b v d : ℕ} (hb : b ≠ 0)
    (hcop : ((2:ℕ)^v).Coprime b) (hd : d ≤ b.primeFactors.card) :
    (v+1)*2^d ≤ ((2:ℕ)^v*b).divisors.card := by
  have hc : 2^d ≤ b.divisors.card := by
    apply (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hd).trans
    rw [Nat.card_divisors hb]
    calc
      2^b.primeFactors.card = ∏ _p ∈ b.primeFactors, (2:ℕ) := by simp
      _ ≤ ∏ p ∈ b.primeFactors, (b.factorization p+1) := by
        apply Finset.prod_le_prod'
        intro p hp
        have hn : b.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
        omega
  rw [hcop.card_divisors_mul, Nat.divisors_prime_pow Nat.prime_two]
  simp only [Finset.card_map, Finset.card_range]
  exact Nat.mul_le_mul_left _ hc

/-- The weighted count makes a predecessor tie or overtake r. -/
theorem no_strict_of_weighted_predecessor {r A b v d : ℕ}
    (hA : 0 < A) (hAr : A < r)
    (hdecomp : r-A = (2:ℕ)^v*b) (hb : b ≠ 0)
    (hcop : ((2:ℕ)^v).Coprime b) (hd : d ≤ b.primeFactors.card)
    (hmargin : r.divisors.card+A ≤ (v+1)*2^d)
    (hstrict : ∀ m : ℕ, m < r → m+m.divisors.card < r+r.divisors.card) :
    False := by
  have ht := weighted_divisor_lower hb hcop hd
  rw [← hdecomp] at ht
  have hm := hstrict (r-A) (by omega)
  omega

#print axioms common_plus_factor_dvd_two
#print axioms weighted_divisor_lower
#print axioms no_strict_of_weighted_predecessor

end W13EvenPower
