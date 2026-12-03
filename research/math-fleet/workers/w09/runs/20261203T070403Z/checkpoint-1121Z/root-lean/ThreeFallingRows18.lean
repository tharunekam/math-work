import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_18 : ThreeFalling.check 18 (denominator 18) (weights 18) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 34 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_18
end MO121687.ThreeData
