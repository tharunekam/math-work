import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_9 : ThreeFalling.check 9 (denominator 9) (weights 9) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 16 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_9
end MO121687.ThreeData
