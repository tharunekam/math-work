import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_7 : ThreeFalling.check 7 (denominator 7) (weights 7) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 12 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_7
end MO121687.ThreeData
