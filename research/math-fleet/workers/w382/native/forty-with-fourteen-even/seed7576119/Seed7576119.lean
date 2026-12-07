import Seed7576119Bound
import InitialEven14

namespace Erdos142Interval90.WholeMask.Seed7576119
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.PhysicalDecision

private theorem held {s : Nat → Bool} (front : FourteenPrefixes.prefix s = 7576119) :
    Known s 23112313996565 :=
  FourteenPrefixes.known_of_prefix (key := 7576119) front (by decide) (by decide +kernel)

theorem upper39 {s : Nat → Bool} (free : Free s 90) (front : FourteenPrefixes.prefix s = 7576119) :
    count s 0 90 ≤ 39 :=
  entire_seed s free (held front) (by intro i hit; simp at hit)

def witness : Nat := 683656305278238657887471415

theorem attained39 : ∃ s : Nat → Bool, Free s 90 ∧ FourteenPrefixes.prefix s = 7576119 ∧ count s 0 90 = 39 := by
  refine ⟨witness.testBit, PackedFree.sound 90 witness (by decide +kernel), ?_, ?_⟩ <;> decide +kernel

end Erdos142Interval90.WholeMask.Seed7576119
