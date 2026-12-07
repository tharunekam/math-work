import DenseCaseFinish
import DensePhysical23Upper
import DensePhysical24Complete

namespace Erdos142Interval90.DenseFinish
open FourTermInterval FourTermInterval.Capped

theorem upper_of_at_least_twenty_three {s : Nat → Bool} (free : Free s 90)
    (high : 23 ≤ count s 0 45) : count s 0 90 ≤ 40 := by
  have cap : count s 0 45 ≤ 24 := bound_sound ForwardCap45.all free 0 45 (by decide)
  have options : count s 0 45 = 23 ∨ count s 0 45 = 24 := by omega
  rcases options with exact23 | exact24
  · exact DensePopulation.P23.upperRecovered free exact23
  · exact DensePopulation.P24.upper free exact24

theorem upper_of_dense_either {s : Nat → Bool} (free : Free s 90)
    (high : 23 ≤ max (count s 0 45) (count s 45 45)) : count s 0 90 ≤ 40 := by
  by_cases left : 23 ≤ count s 0 45
  · exact upper_of_at_least_twenty_three free left
  · have right : 23 ≤ count s 45 45 := by
      rcases Nat.le_total (count s 0 45) (count s 45 45) with le | ge
      · simpa only [Nat.max_eq_right le] using high
      · rw [Nat.max_eq_left ge] at high
        omega
    have swap : count (Orientation.reflect 90 s) 0 45 = count s 45 45 :=
      Orientation.count_reflect s 90 0 45 (by decide)
    have whole : count (Orientation.reflect 90 s) 0 90 = count s 0 90 :=
      Orientation.count_reflect s 90 0 90 (by decide)
    rw [←whole]
    exact upper_of_at_least_twenty_three (Orientation.free_reflect free) (swap.symm ▸ right)

end Erdos142Interval90.DenseFinish
