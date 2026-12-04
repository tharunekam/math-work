/- SPDX-License-Identifier: Apache-2.0
Below omega^5 exactly one countable exponent remains outside this
classification, namely omega^3. No answer is assigned at the omitted point.
-/
import W19FourCoreNegative
import W19IsolatedCore
namespace W19RangeFive
open Ordinal Cardinal W19OrdinalFrontier W19InitialRange
universe u

theorem fourth_negative : ¬ Ramsey ((ω : Ordinal.{u}) ^ (4 : Ordinal.{u})) := by
  unfold Ramsey
  have h : (ω : Ordinal.{u}) ^ (4 : Ordinal.{u}) = ω ^ (4 : ℕ) := by
    have e : ((4 : ℕ) : Ordinal.{u}) = 4 := by norm_num
    rw [← e,Ordinal.opow_natCast]
  rw [h]
  exact W19FourCoreNegative.negative

theorem negative_band (β : Ordinal.{u}) (hc : β.card ≤ ℵ₀)
    (lo : (ω : Ordinal.{u}) ^ (3 : Ordinal.{u}) < β) (hi : β < ω ^ (5 : Ordinal.{u})) :
    ¬ Ramsey β := W19IsolatedCore.between_three_and_five hc lo hi fourth_negative

theorem iff_below_five_except_three (β : Ordinal.{u}) (hc : β.card ≤ ℵ₀)
    (hi : β < (ω : Ordinal.{u}) ^ (5 : Ordinal.{u})) (hne : β ≠ ω ^ (3 : Ordinal.{u})) :
    Ramsey β ↔ β = 0 ∨ β = 1 ∨ β = 2 ∨ β = ω ∨ β = ω ^ (2 : Ordinal.{u}) := by
  constructor
  · intro hr
    rcases lt_or_gt_of_ne hne with lo|lo
    · exact (iff_before_first_open _ hc lo).mp hr
    · exact (negative_band _ hc lo hi hr).elim
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact W19SmallRamsey.Ramsey_zero
    · exact W19SmallRamsey.Ramsey_one
    · exact W19Specker.Ramsey_two
    · exact W19ChangPositive.ordinalCardinalRamsey_omega_opow_omega 3
    · unfold Ramsey
      rw [omega_square_exponent]
      exact W19SchipperusTwoPositive.ordinalCardinalRamsey_double_omega_square

end W19RangeFive
