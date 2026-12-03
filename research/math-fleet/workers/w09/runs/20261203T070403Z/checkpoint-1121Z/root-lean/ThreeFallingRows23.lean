import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_23 : ThreeFalling.check 23 (denominator 23) (weights 23) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 44 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_23
end MO121687.ThreeData
