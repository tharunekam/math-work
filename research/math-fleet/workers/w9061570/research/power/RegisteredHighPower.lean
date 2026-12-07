import RegisteredPowerBounds

namespace OeisA67599Research

private theorem primeBlock_map_strict (n : Nat) (ps : List Nat)
    (hd : ps.Nodup) (hs : ps.Pairwise (· ≤ ·)) :
    (ps.map (canonicalFactorBlock n)).Pairwise (fun x y => x.prime < y.prime) := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    rcases List.nodup_cons.mp hd with ⟨hnmem, hnd⟩
    rcases List.pairwise_cons.mp hs with ⟨hple, hsort⟩
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih hnd hsort⟩
    intro b hb
    rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩
    change p < q
    have hle := hple q hq
    have hne : p ≠ q := by
      intro heq
      subst q
      exact hnmem hq
    omega

theorem canonical_blocks_strict (n : Nat) :
    (canonicalFactorBlocks n).Pairwise (fun x y => x.prime < y.prime) :=
  primeBlock_map_strict n _ (canonical_primes_nodup n) (canonical_primes_sorted n)

theorem canonical_exponent_ge_power (m k : Nat) {b : FactorBlock}
    (hb : b ∈ canonicalFactorBlocks (m ^ k)) : k ≤ b.exponent := by
  rcases List.mem_map.mp hb with ⟨p, hp, rfl⟩
  have hpin : p ∈ (m ^ k).primeFactorsList := List.mem_dedup.mp hp
  have hpos : 0 < (m ^ k).primeFactorsList.count p := List.count_pos_iff.mpr hpin
  have hc : 1 ≤ m.primeFactorsList.count p := by
    by_contra h
    have hz : m.primeFactorsList.count p = 0 := by omega
    rw [registered_exponent_power, hz, Nat.mul_zero] at hpos
    omega
  change k ≤ (m ^ k).primeFactorsList.count p
  rw [registered_exponent_power]
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left k hc

private theorem canonical_block_prime_dvd_base (m k : Nat) {b : FactorBlock}
    (hb : b ∈ canonicalFactorBlocks (m ^ k)) : b.prime ∣ m := by
  rcases List.mem_map.mp hb with ⟨p, hp, rfl⟩
  have hpin : p ∈ (m ^ k).primeFactorsList := List.mem_dedup.mp hp
  exact (Nat.prime_of_mem_primeFactorsList hpin).dvd_of_dvd_pow
    (Nat.dvd_of_mem_primeFactorsList hpin)

private theorem high_power_initial_two {a E : Nat} (ha : 5 ≤ a) (he : a < E)
    (hsmall : a < 10 → E ≤ 10) (hwidth : E ≤ 10 * a) :
    2 * E + a + 1 ≤ 2 ^ a := by
  have h := initial_block_ratio_bound (p := 2) (r := 5)
    (by decide) (by decide) ha he hsmall hwidth
  change (2 * E + a + 1) * 32 ≤ 30 * 2 ^ a at h
  omega

private theorem high_power_three_width (b : FactorBlock) (hp : b.prime = 3)
    (ha : 5 ≤ b.exponent) (hw : b.primeWidth ≤ 10)
    (hsmall : b.exponent < 10 → b.exponentWidth ≤ 10)
    (hwidth : b.exponentWidth ≤ 10 * b.exponent) :
    b.primeWidth * b.exponentWidth ≤ b.prime ^ b.exponent := by
  have hplace := exponent_width_after_small_power (p := 3) (r := 5)
    (by decide) (by decide) hsmall hwidth
  have hbase : 1 * b.primeWidth * 10 ≤ 1 * 3 ^ 5 := by
    change 1 * b.primeWidth * 10 ≤ 243
    omega
  have h := terminal_width_budget (q := 3) (P := b.primeWidth)
    (r := 5) (K := 10) (B := 1) (F := 1) ha hplace hbase
  simpa only [hp, Nat.one_mul] using h

/-- Every power of order at least five decreases. The fourth power of an odd
base decreases as well. Both statements use the original registered encoding. -/
theorem registered_high_power_lt {m k : Nat} (hk : 4 ≤ k) (hn : 2 ≤ m ^ k)
    (hmode : 5 ≤ k ∨ ¬ 2 ∣ m) : OeisA67599.a (m ^ k) < m ^ k := by
  have hproduct := registered_product_eq (n := m ^ k) (by omega)
  have hstrict := canonical_blocks_strict (m ^ k)
  rw [registered_encoding_eq_factorCode hn]
  cases hlist : canonicalFactorBlocks (m ^ k) with
  | nil =>
    rw [hlist] at hproduct
    change 1 = m ^ k at hproduct
    omega
  | cons first rest =>
    have hfirst : first ∈ canonicalFactorBlocks (m ^ k) := by
      rw [hlist]
      exact List.Mem.head rest
    have hfirstExp := canonical_exponent_ge_power m k hfirst
    rcases canonical_block_conditions hfirst with
      ⟨hprime, _, _, he, _, hwidth, _, hsmall⟩
    have htwo : first.prime = 2 → 5 ≤ k := by
      intro hp
      rcases hmode with hk5 | hnd
      · exact hk5
      · have hd := canonical_block_prime_dvd_base m k hfirst
        rw [hp] at hd
        exact False.elim (hnd hd)
    have hstart : first.prime * first.exponentWidth + first.exponent + 1 ≤
        first.prime ^ first.exponent := by
      by_cases hp2 : first.prime = 2
      · rw [hp2]
        exact high_power_initial_two (Nat.le_trans (htwo hp2) hfirstExp) he hsmall hwidth
      by_cases hp3 : first.prime = 3
      · rw [hp3]
        exact cubefull_initial_three_gain (by omega) he hsmall hwidth
      have hne4 : first.prime ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hprime)
      have hleast := hprime.two_le
      have hgain := cubefull_initial_large_gain (p := first.prime)
        (a := first.exponent) (by omega) (by omega) he hsmall hwidth
      omega
    rw [hlist] at hstrict
    have hrest : ∀ b ∈ rest, b.prime < b.primeWidth ∧
        b.exponent < b.exponentWidth ∧
        b.primeWidth * b.exponentWidth ≤ b.prime ^ b.exponent := by
      intro b hb
      have hmem : b ∈ canonicalFactorBlocks (m ^ k) := by
        rw [hlist]
        exact List.Mem.tail first hb
      have ha := canonical_exponent_ge_power m k hmem
      rcases canonical_block_conditions hmem with
        ⟨hbPrime, _, hbp, hbe, hbpWidth, hbeWidth, _, hbeSmall⟩
      refine ⟨hbp, hbe, ?_⟩
      by_cases hlarge : 5 ≤ b.prime
      · exact cubefull_block_width b hlarge (by omega)
          (canonical_prime_width_small hmem) hbpWidth hbeSmall hbeWidth
      have hafter : first.prime < b.prime := (List.pairwise_cons.mp hstrict).1 b hb
      have hleast := hprime.two_le
      have hne4 : b.prime ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hbPrime)
      have hp3 : b.prime = 3 := by omega
      have hk5 := htwo (by omega)
      exact high_power_three_width b hp3 (by omega)
        (canonical_prime_width_small hmem (by omega)) hbeSmall hbeWidth
    have htail := factor_tail_strict rest
      (first.prime * first.exponentWidth + first.exponent)
      (first.prime ^ first.exponent) hstart hrest
    rw [hlist] at hproduct
    change first.prime ^ first.exponent * factorProduct rest = m ^ k at hproduct
    change factorCode rest
      ((0 * first.primeWidth + first.prime) * first.exponentWidth + first.exponent) < m ^ k
    rw [← hproduct]
    simpa only [Nat.zero_mul, Nat.zero_add] using htail

end OeisA67599Research
