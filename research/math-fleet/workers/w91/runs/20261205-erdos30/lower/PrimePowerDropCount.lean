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

/-- Include the starts supplied by the two dyadic endpoints, counting each
root once even when an odd prime power supplies the same start. -/
def covered (Y : ℕ) : Finset ℕ :=
  insert Y (insert (2*Y-1) (oddPrimePowers Y ∪ (oddPrimePowers Y).image (fun q => q-1)))

theorem covered_le_drops (a : ℕ) (ha : 1 ≤ a) :
    (covered (2^a)).card ≤ (drops (2^a)).card := by
  let Y := 2^a
  have hY : 2 ≤ Y :=
    show (2:ℕ)^1 ≤ 2^a from Nat.pow_le_pow_right (by decide) ha
  have put {x : ℕ} (hlo : Y ≤ x) (hhi : x < 2*Y) (hs : x+1 ≤ squareSize x) :
      x ∈ starts Y 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo,hhi⟩,by simpa only [Nat.add_zero] using hs⟩
  have hS : covered Y ⊆ starts Y 0 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact put le_rfl (by omega)
        (W38.BoseChowlaField.primePower_square_lower 2 a Nat.prime_two (by omega))
    rcases Finset.mem_insert.mp hx with rfl | hx
    · have he : 2^(a+1)=2*Y := by dsimp [Y]; rw [pow_succ, Nat.mul_comm]
      have h := W38.PrimePowerEmptyArc.prime_power_square_predecessor 2 (a+1)
        Nat.prime_two (by omega) (by rw [he]; omega)
      rw [he] at h
      exact put (by omega) (by omega) (by omega)
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨hr,_,hpow⟩ := Finset.mem_filter.mp hx
      obtain ⟨hl,hu⟩ := Finset.mem_Ioo.mp hr
      obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff x).mp hpow
      exact put hl.le hu (W38.BoseChowlaField.primePower_square_lower p e hp he.ne')
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hr,_,hpow⟩ := Finset.mem_filter.mp hq
      obtain ⟨hl,hu⟩ := Finset.mem_Ioo.mp hr
      obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff q).mp hpow
      have h := W38.PrimePowerEmptyArc.prime_power_square_predecessor p e hp he.ne' (by omega)
      exact put (by omega) (by omega) (by omega)
  exact (Finset.card_le_card hS).trans (starts_le_drops a 0 ha)

/-- At Y=32 both endpoints add a start. The seven primes and the prime square 49
supply sixteen more. -/
theorem at_least_eighteen : 18 ≤ (drops 32).card := by
  have h := covered_le_drops 5 (by decide)
  have hc : (covered (2^5)).card = 18 := by decide +kernel
  rw [hc] at h
  exact h

end W91.PrimePowerDropCount
