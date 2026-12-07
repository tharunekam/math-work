import MixedRouteComplete
import LeftZddComplete

namespace FourTermInterval.LeftZdd
open FourTermInterval.Extrema
open Erdos142Interval90.WholeRight (Bank Safe survivorWords)
open Erdos142Interval90.PhysicalDecision (Known)

theorem known_left_mask (s : Nat → Bool) : Known s (Extrema.mask s 0 45) := by
  intro i on
  have inside : i < 45 := by
    by_contra! far
    have off := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (TruthColumns.mask_bounded s 0 45)
      (Nat.pow_le_pow_right Nat.zero_lt_two far))
    exact Bool.noConfusion (on.symm.trans off)
  exact ⟨by omega,by simpa only [Nat.zero_add] using (mask_testBit s 0 45 i inside).symm.trans on⟩

theorem safe_physical_mask (bank : Bank survivorWords) (coverage : Footprints)
    {s : Nat → Bool} (free : Free s 45) (weight : count s 0 45 = 21) :
    Safe (Extrema.mask s 0 45) :=
  word_from_all all_physical_routed bank coverage (all_physical_left free weight)

theorem balanced_right_bound (bank : Bank survivorWords) (coverage : Footprints)
    {s : Nat → Bool} (free : Free s 90) (weight : count s 0 45 = 21) :
    count s 45 45 ≤ 19 := by
  have prefix : Free s 45 := by
    intro a d pos inside
    exact free a d pos (by omega)
  exact safe_physical_mask bank coverage prefix weight s free (known_left_mask s)

theorem balanced_total_bound (bank : Bank survivorWords) (coverage : Footprints)
    {s : Nat → Bool} (free : Free s 90) (weight : count s 0 45 = 21) :
    count s 0 90 ≤ 40 := by
  have right := balanced_right_bound bank coverage free weight
  have total : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  omega

#print axioms balanced_right_bound
#print axioms balanced_total_bound
end FourTermInterval.LeftZdd
