import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_33 : ThreeFalling.check 33 (denominator 33) (weights 33) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 64 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_33
end MO121687.ThreeData
