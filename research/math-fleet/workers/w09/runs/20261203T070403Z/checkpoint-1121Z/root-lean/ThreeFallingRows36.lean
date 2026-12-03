import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_36 : ThreeFalling.check 36 (denominator 36) (weights 36) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 70 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_36
end MO121687.ThreeData
