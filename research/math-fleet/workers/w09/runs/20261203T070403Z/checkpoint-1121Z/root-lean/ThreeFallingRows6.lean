import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_6 : ThreeFalling.check 6 (denominator 6) (weights 6) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 10 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_6
end MO121687.ThreeData
