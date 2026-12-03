import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_17 : ThreeFalling.check 17 (denominator 17) (weights 17) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 32 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_17
end MO121687.ThreeData
