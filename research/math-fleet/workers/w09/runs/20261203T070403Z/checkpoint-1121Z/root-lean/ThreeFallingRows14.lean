import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_14 : ThreeFalling.check 14 (denominator 14) (weights 14) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 26 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_14
end MO121687.ThreeData
