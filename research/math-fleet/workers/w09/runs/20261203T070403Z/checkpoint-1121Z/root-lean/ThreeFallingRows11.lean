import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_11 : ThreeFalling.check 11 (denominator 11) (weights 11) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 20 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_11
end MO121687.ThreeData
