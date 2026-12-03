import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_30 : ThreeFalling.check 30 (denominator 30) (weights 30) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 58 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_30
end MO121687.ThreeData
