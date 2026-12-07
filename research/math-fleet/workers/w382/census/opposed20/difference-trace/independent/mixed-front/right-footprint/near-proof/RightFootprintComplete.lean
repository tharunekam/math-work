import RightWeight6Results
import RightWeight7Results
import RightWeight8Results
import RightWeight9Results
import HighNearPositive
import HighNearResults

namespace Erdos142Interval90.RightFootprint
open FourTermInterval FourTermInterval.Extrema

abbrev PositiveNear := fun p => Positive22.member p = true

theorem middle_weights {s : Nat → Bool} (free : Free s 90)
    (k : Nat) (lo : 6 ≤ k) (hi : k ≤ 9) (near : count s 45 22 = k)
    (far : 20-k ≤ count s 67 23) : HasFootprint s PositiveNear := by
  have options : k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  rcases options with rfl | rfl | rfl | rfl
  · exact Weight6.routes free (by omega) far
  · exact Weight7.routes free (by omega) far
  · exact Weight8.routes free (by omega) far
  · exact Weight9.routes free (by omega) far

theorem right_twenty_has_positive {s : Nat → Bool}
    (free : Free s 90) (large : 20 ≤ count s 45 45) : HasFootprint s PositiveNear := by
  apply all_right_weights free large (middle_weights free)
  intro high
  let front := fun j => s (45+j)
  have hfree : Free front 22 := free_translate free (by decide : 45+22 ≤ 90)
  have same : count front 0 22 = count s 45 22 := by
    simpa only [front,Nat.add_zero] using count_translate s 45 0 22
  have enough : 10 ≤ count front 0 22 := by omega
  exact HighNear.routed_to_positive (HighNear.high_near hfree enough)

#print axioms right_twenty_has_positive
end Erdos142Interval90.RightFootprint
