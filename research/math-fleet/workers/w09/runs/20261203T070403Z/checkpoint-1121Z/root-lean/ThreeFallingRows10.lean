import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_10 : ThreeFalling.check 10 (denominator 10) (weights 10) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 18 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_10
end MO121687.ThreeData
