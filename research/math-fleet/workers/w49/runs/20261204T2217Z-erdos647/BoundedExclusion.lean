import WheelCoverFull
import IntervalBridge

/-! The exact Erdős 647 endpoint inequality fails on the interval from just above 10¹³ through 2·10¹³. This file combines the necessary wheel with all upper interval blocks. -/

open ArithmeticFunction.sigma

namespace W49.FrontierInterval

/-- Every endpoint strictly beyond 10¹³ and at most twice that distance
fails the same supremum inequality appearing in the upstream existential. -/
theorem doubling_interval_exclusion :
    ∀ n : ℕ, 10000000000000 < n → n ≤ 20000000000000 →
      ¬ (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2 := by
  apply interval_of_wheel_cover
  intro i hi
  let n := 360360 * (27750028 + i)
  change ¬ W49.FrontierWheelMath.Good n
  apply W49.WheelCover.doubling_wheel_exclusion
  · dsimp [n]
    omega
  · dsimp [n]
    omega
  · exact ⟨27750028 + i, rfl⟩

#print axioms W49.FrontierInterval.doubling_interval_exclusion

end W49.FrontierInterval
