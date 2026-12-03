import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_39 : ThreeFalling.check 39 (denominator 39) (weights 39) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 76 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_39
end MO121687.ThreeData
