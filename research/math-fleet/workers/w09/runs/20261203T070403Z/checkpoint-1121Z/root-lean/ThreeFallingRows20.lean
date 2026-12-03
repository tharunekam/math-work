import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_20 : ThreeFalling.check 20 (denominator 20) (weights 20) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 38 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_20
end MO121687.ThreeData
