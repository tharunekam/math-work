import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_35 : ThreeFalling.check 35 (denominator 35) (weights 35) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 68 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_35
end MO121687.ThreeData
