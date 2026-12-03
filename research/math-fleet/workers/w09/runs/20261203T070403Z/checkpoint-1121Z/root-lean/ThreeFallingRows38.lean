import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_38 : ThreeFalling.check 38 (denominator 38) (weights 38) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 74 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_38
end MO121687.ThreeData
