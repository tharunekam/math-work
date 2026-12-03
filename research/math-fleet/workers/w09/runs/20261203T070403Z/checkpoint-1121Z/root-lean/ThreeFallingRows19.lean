import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_19 : ThreeFalling.check 19 (denominator 19) (weights 19) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 36 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_19
end MO121687.ThreeData
