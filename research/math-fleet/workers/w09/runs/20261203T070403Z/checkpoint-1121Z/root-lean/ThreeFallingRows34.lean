import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_34 : ThreeFalling.check 34 (denominator 34) (weights 34) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 66 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_34
end MO121687.ThreeData
