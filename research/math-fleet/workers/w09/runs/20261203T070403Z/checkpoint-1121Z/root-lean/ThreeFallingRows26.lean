import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_26 : ThreeFalling.check 26 (denominator 26) (weights 26) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 50 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_26
end MO121687.ThreeData
