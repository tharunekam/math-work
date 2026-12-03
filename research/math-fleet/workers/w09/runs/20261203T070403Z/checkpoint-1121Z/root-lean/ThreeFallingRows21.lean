import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_21 : ThreeFalling.check 21 (denominator 21) (weights 21) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 40 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_21
end MO121687.ThreeData
