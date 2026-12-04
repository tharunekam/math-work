import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Gold
import FleetResearch.W23.A401119.ModEightExhaustion
import Mathlib

/-! Logical assembly of the three exhaustive normalized-witness conditions
for oeis-a401119 (@max-otc). No exhaustive witness claim is assumed or proved. -/

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem mod_four_two_count_iff_outsiders {n : ℕ} (hn : 12 ≤ n) (hm : n % 4 = 2) :
    a n = 2 * Nat.totient (n / 2) + 1 ↔ outsidersHaveSix n (explicitOrbitFamily n) := by
  have he : Even n := Nat.even_iff.mpr (by omega)
  exact (mod_four_count_iff_explicit_exhaustive hn hm).trans
    (outsiders_have_six_iff_subset (by omega : 0 < n) he (explicitOrbitFamily n)).symm

theorem all_cases_iff_six_point_exhaustion :
    (∀ n : ℕ, 12 ≤ n → Even n →
      (n % 4 = 2 → a n = 2 * Nat.totient (n / 2) + 1) ∧
      (n % 8 = 4 → a n = 3) ∧ (n % 8 = 0 → a n = 1)) ↔
    (∀ n : ℕ, 12 ≤ n → Even n →
      (n % 4 = 2 → outsidersHaveSix n (explicitOrbitFamily n)) ∧
      (n % 8 = 4 → outsidersHaveSix n (brackenNamedOrbitFamily n)) ∧
      (n % 8 = 0 → outsidersHaveSix n (ordinaryInverseOrbitFamily n))) := by
  constructor
  · intro h n hn he
    obtain ⟨h2, h4, h0⟩ := h n hn he
    exact ⟨fun hm => (mod_four_two_count_iff_outsiders hn hm).mp (h2 hm),
      fun hm => (mod_eight_four_count_iff_outsiders hn hm).mp (h4 hm),
      fun hm => (mod_eight_zero_count_iff_outsiders hn hm).mp (h0 hm)⟩
  · intro h n hn he
    obtain ⟨h2, h4, h0⟩ := h n hn he
    exact ⟨fun hm => (mod_four_two_count_iff_outsiders hn hm).mpr (h2 hm),
      fun hm => (mod_eight_four_count_iff_outsiders hn hm).mpr (h4 hm),
      fun hm => (mod_eight_zero_count_iff_outsiders hn hm).mpr (h0 hm)⟩

end MathFleet.W23.A401119
