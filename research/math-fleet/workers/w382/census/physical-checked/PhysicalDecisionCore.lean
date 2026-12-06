import PhysicalDecision
import ForwardCap44
import TruthSelections
import Extrema

namespace Erdos142Interval90.PhysicalDecision.Checked
open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped

abbrev intervalCaps : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23]
theorem validCaps : CapsValid intervalCaps := ForwardCap44.all

theorem result {s : Nat → Bool} {w target : Nat} (free : Free s 90) (fixed : mask s 0 45 = w)
    (cert : Certificate) (ok : cert.check intervalCaps target w 0 = true) : count s 45 45 ≤ target := by
  apply cert.sound free validCaps target w 0 _ _ ok
  · intro i hit
    by_cases early : i < 45
    · have bit := mask_testBit s 0 45 i early
      rw [fixed, Nat.zero_add] at bit
      exact ⟨by omega,bit.symm.trans hit⟩
    · have small := Erdos142Interval90.TruthColumns.mask_bounded s 0 45
      rw [fixed] at small
      have off := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
        (Nat.pow_le_pow_right Nat.zero_lt_two (show 45 ≤ i by omega)))
      exact False.elim (Bool.noConfusion (hit.symm.trans off))
  · intro i h
    simp only [Nat.zero_testBit] at h
    exact False.elim (Bool.noConfusion h)
end Erdos142Interval90.PhysicalDecision.Checked
