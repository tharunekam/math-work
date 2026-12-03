import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_13 : ThreeFalling.check 13 (denominator 13) (weights 13) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 24 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_13
end MO121687.ThreeData
