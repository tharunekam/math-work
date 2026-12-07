import FactorEncoding
import Mathlib.Data.Nat.Prime.Basic
import FactorEndBounds

namespace OeisA67599Research

/-- The prime coordinate of every registered block has its actual decimal width. -/
theorem canonical_prime_width_small {n : Nat} {b : FactorBlock}
    (hb : b ∈ canonicalFactorBlocks n) (hsmall : b.prime < 10) :
    b.primeWidth ≤ 10 := by
  rcases List.mem_map.mp hb with ⟨p, _, rfl⟩
  exact decimal_width_small hsmall

/-- An actual cube-full integer whose prime factors are all at least five
has a strictly smaller registered factor encoding. -/
theorem registered_cubefull_large_primes_lt {n : Nat} (hn : 2 ≤ n)
    (hblocks : ∀ b ∈ canonicalFactorBlocks n, 5 ≤ b.prime ∧ 3 ≤ b.exponent) :
    OeisA67599.a n < n := by
  have hproduct := registered_product_eq (n := n) (by omega)
  rw [registered_encoding_eq_factorCode hn]
  cases hlist : canonicalFactorBlocks n with
  | nil =>
    rw [hlist] at hproduct
    change 1 = n at hproduct
    omega
  | cons first rest =>
    have hmem : first ∈ canonicalFactorBlocks n := by
      rw [hlist]
      exact List.Mem.head rest
    have hb := hblocks first hmem
    rcases canonical_block_conditions hmem with
      ⟨_, _, _, he, _, hw, _, hsmall⟩
    have hgain := cubefull_initial_large_gain hb.1 hb.2 he hsmall hw
    have hstart : first.prime * first.exponentWidth + first.exponent + 1 ≤
        first.prime ^ first.exponent := by omega
    have hrest : ∀ b ∈ rest, b.prime < b.primeWidth ∧
        b.exponent < b.exponentWidth ∧
        b.primeWidth * b.exponentWidth ≤ b.prime ^ b.exponent := by
      intro b hbr
      have hwhole : b ∈ canonicalFactorBlocks n := by
        rw [hlist]
        exact List.Mem.tail first hbr
      have hx := hblocks b hwhole
      rcases canonical_block_conditions hwhole with
        ⟨_, _, hp, he, hpWidth, heWidth, _, heSmall⟩
      exact ⟨hp, he, cubefull_block_width b hx.1 hx.2
        (canonical_prime_width_small hwhole) hpWidth heSmall heWidth⟩
    have htail := factor_tail_strict rest
      (first.prime * first.exponentWidth + first.exponent)
      (first.prime ^ first.exponent) hstart hrest
    rw [hlist] at hproduct
    change first.prime ^ first.exponent * factorProduct rest = n at hproduct
    change factorCode rest
      ((0 * first.primeWidth + first.prime) * first.exponentWidth + first.exponent) < n
    rw [← hproduct]
    simpa only [Nat.zero_mul, Nat.zero_add] using htail

/-- A power of order at least three, based at an integer coprime to six,
cannot witness the registered fixed-point conjecture. -/
theorem registered_power_coprime_six_lt {m k : Nat} (hk : 3 ≤ k)
    (hn : 2 ≤ m ^ k) (htwo : ¬ 2 ∣ m) (hthree : ¬ 3 ∣ m) :
    OeisA67599.a (m ^ k) < m ^ k := by
  apply registered_cubefull_large_primes_lt hn
  intro b hb
  have ha := canonical_power_exponent_ge m k hk hb
  rcases List.mem_map.mp hb with ⟨p, hp, rfl⟩
  have hpin : p ∈ (m ^ k).primeFactorsList := List.mem_dedup.mp hp
  have hprime := Nat.prime_of_mem_primeFactorsList hpin
  have hd := hprime.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactorsList hpin)
  have hp2 := hprime.two_le
  have hne2 : p ≠ 2 := fun h => htwo (h ▸ hd)
  have hne3 : p ≠ 3 := fun h => hthree (h ▸ hd)
  have hne4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hprime)
  exact ⟨by change 5 ≤ p; omega, ha⟩

end OeisA67599Research
