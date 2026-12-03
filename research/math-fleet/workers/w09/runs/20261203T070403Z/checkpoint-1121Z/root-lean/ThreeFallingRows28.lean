import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_28 : ThreeFalling.check 28 (denominator 28) (weights 28) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 54 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_28
end MO121687.ThreeData
