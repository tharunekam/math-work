import ActivePartitions
import Mathlib.Tactic.IntervalCases

namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem active_29 (j : ℕ) (hj : j<29) : activeChunk 29 j=true := by
  interval_cases j <;> decide +kernel

#print axioms active_29
end MO121687.FiniteGrid
