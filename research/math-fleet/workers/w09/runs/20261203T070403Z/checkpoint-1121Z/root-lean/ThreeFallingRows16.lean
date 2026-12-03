import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_16 : ThreeFalling.check 16 (denominator 16) (weights 16) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 30 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_16
end MO121687.ThreeData
