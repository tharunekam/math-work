import DoublePrimeDropCount
import Mathlib.Algebra.IsPrimePow

/-! Odd prime powers give disjoint pairs of starting indices for strict
doubling failures. The cardinality counts distinct roots, so a prime power
has one contribution regardless of how it was enumerated. -/

namespace W91.PrimePowerDropCount

open W91.DyadicDropCount W91.DoublePrimeDropCount W91.ExactDoublingObstruction

def oddPrimePowers (Y : ℕ) : Finset ℕ :=
  (Finset.Ioo Y (2*Y)).filter fun q => q % 2 = 1 ∧ IsPrimePow q

theorem twice_odd_prime_power_count_le_drops (a : ℕ) (ha : 1 ≤ a) :
    2*(oddPrimePowers (2^a)).card ≤ (drops (2^a)).card := by
  apply odd_surplus_pairs_le_drops a ha
  intro q hq
  obtain ⟨hr,hodd,hpow⟩ := Finset.mem_filter.mp hq
  obtain ⟨hl,hu⟩ := Finset.mem_Ioo.mp hr
  have hY : 2 ≤ 2^a :=
    show (2:ℕ)^1 ≤ 2^a from Nat.pow_le_pow_right (by decide) ha
  obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff q).mp hpow
  exact ⟨hl,hu,hodd,
    W38.PrimePowerEmptyArc.prime_power_square_predecessor p e hp he.ne' (by omega),
    W38.BoseChowlaField.primePower_square_lower p e hp he.ne'⟩

/-- The shell (16,32) has five primes and the additional odd powers 25 and 27. -/
theorem at_least_fourteen : 14 ≤ (drops 16).card := by
  have h := twice_odd_prime_power_count_le_drops 4 (by decide)
  have hc : (oddPrimePowers (2^4)).card = 7 := by decide +kernel
  rw [hc] at h
  exact h

/-- A start belongs if either of its two consecutive orders is a prime power.
This includes both endpoint powers of two, and counts each common start once. -/
def covered (Y : ℕ) : Finset ℕ :=
  (Finset.Ico Y (2*Y)).filter fun m => IsPrimePow m ∨ IsPrimePow (m+1)

theorem covered_subset_starts (a : ℕ) (ha : 1 ≤ a) :
    covered (2^a) ⊆ starts (2^a) 0 := by
  have hY : 2 ≤ 2^a :=
    show (2:ℕ)^1 ≤ 2^a from Nat.pow_le_pow_right (by decide) ha
  intro m hm
  obtain ⟨hr,hpow⟩ := Finset.mem_filter.mp hm
  have hlow := (Finset.mem_Ico.mp hr).1
  refine Finset.mem_filter.mpr ⟨hr,?_⟩
  change m+1+0 ≤ squareSize m
  rw [Nat.add_zero]
  rcases hpow with hleft | hright
  · obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff m).mp hleft
    exact W38.BoseChowlaField.primePower_square_lower p e hp he.ne'
  · obtain ⟨p,e,hp,he,heq⟩ := (isPrimePow_nat_iff (m+1)).mp hright
    have h := W38.PrimePowerEmptyArc.prime_power_square_predecessor p e hp he.ne' (by omega)
    rw [heq, Nat.add_sub_cancel] at h
    exact h

theorem covered_le_drops (a : ℕ) (ha : 1 ≤ a) :
    (covered (2^a)).card ≤ (drops (2^a)).card :=
  (Finset.card_le_card (covered_subset_starts a ha)).trans (starts_le_drops a 0 ha)

/-- At Y=32 both endpoints add a start. The seven primes and the prime square 49
supply sixteen more. -/
theorem at_least_eighteen : 18 ≤ (drops 32).card := by
  have h := covered_le_drops 5 (by decide)
  have hc : (covered (2^5)).card = 18 := by decide +kernel
  rw [hc] at h
  exact h

end W91.PrimePowerDropCount
