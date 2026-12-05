import DyadicDropCount
import BoseChowlaField
import Mathlib.Data.Nat.Prime.Basic

/-! Each odd prime in a dyadic shell supplies two distinct starting indices:
the Bose square at the prime and the square at its predecessor. -/

namespace W91.DoublePrimeDropCount

open W91.DyadicDropCount W91.ExactDoublingObstruction

/-- The two starting indices for different odd roots cannot overlap. -/
theorem odd_surplus_pairs_le_drops (a : ℕ) (ha : 1 ≤ a) (P : Finset ℕ)
    (hP : ∀ q ∈ P, 2^a < q ∧ q < 2*2^a ∧ q % 2 = 1 ∧
      q ≤ squareSize (q-1) ∧ q+1 ≤ squareSize q) :
    2*P.card ≤ (drops (2^a)).card := by
  let f : ℕ × ℕ → ℕ := fun u => u.1 - 1 + u.2
  have hc : (P ×ˢ Finset.range 2).card ≤ (starts (2^a) 0).card := by
    apply Finset.card_le_card_of_injOn f
    · rintro ⟨q,t⟩ h
      obtain ⟨hq,ht⟩ := Finset.mem_product.mp h
      obtain ⟨hlo,hhi,_,hl,hr⟩ := hP q hq
      have ht' : t < 2 := Finset.mem_range.mp ht
      have hq₁ : 1 ≤ q := by omega
      change q-1+t ∈ starts (2^a) 0
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · simpa only [Nat.add_zero, Nat.sub_add_cancel hq₁] using hl
      · simpa only [Nat.add_zero, Nat.sub_add_cancel hq₁] using hr
    · rintro ⟨q,t⟩ hq ⟨r,s⟩ hr h
      obtain ⟨hqP,ht⟩ := Finset.mem_product.mp hq
      obtain ⟨hrP,hs⟩ := Finset.mem_product.mp hr
      have hqt := Finset.mem_range.mp ht
      have hrs := Finset.mem_range.mp hs
      obtain ⟨hlq,_,hoq,_,_⟩ := hP q hqP
      obtain ⟨hlr,_,hor,_,_⟩ := hP r hrP
      change q-1+t=r-1+s at h
      exact Prod.ext (by omega) (by omega)
  rw [Finset.card_product, Finset.card_range, Nat.mul_comm] at hc
  exact hc.trans (starts_le_drops a 0 ha)

/-- Twice the number of primes in the dyadic interval bounds the number
of distinct strict failures of exact doubling. -/
theorem twice_prime_count_le_drops (a : ℕ) (ha : 1 ≤ a) :
    2*((Finset.Ioc (2^a) (2*2^a)).filter Nat.Prime).card ≤ (drops (2^a)).card := by
  apply odd_surplus_pairs_le_drops a ha
  intro q hq
  obtain ⟨hr,hprime⟩ := Finset.mem_filter.mp hq
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hr
  have hY : 2 ≤ 2^a := (show (2:ℕ)^1 ≤ 2^a from Nat.pow_le_pow_right (by decide) ha)
  have hodd : q % 2 = 1 := hprime.eq_two_or_odd.resolve_left (by omega)
  have hmid : q < 2*2^a := by omega
  have hpred : q ≤ squareSize (q-1) := by
    simpa only [pow_one] using
      W38.PrimePowerEmptyArc.prime_power_square_predecessor q 1 hprime (by decide)
        (show 2 < q^1 by simpa only [pow_one] using (show 2 < q by omega))
  exact ⟨hl,hmid,hodd,hpred,W38.BoseChowlaField.prime_square_lower q hprime⟩

end W91.DoublePrimeDropCount
