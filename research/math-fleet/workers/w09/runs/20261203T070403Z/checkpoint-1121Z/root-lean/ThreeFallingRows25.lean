import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_25 : ThreeFalling.check 25 (denominator 25) (weights 25) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 48 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_25
end MO121687.ThreeData
