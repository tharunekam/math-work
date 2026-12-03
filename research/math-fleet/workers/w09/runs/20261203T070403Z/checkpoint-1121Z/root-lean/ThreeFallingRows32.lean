import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_32 : ThreeFalling.check 32 (denominator 32) (weights 32) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 62 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_32
end MO121687.ThreeData
