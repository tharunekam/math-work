import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_29 : ThreeFalling.check 29 (denominator 29) (weights 29) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 56 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_29
end MO121687.ThreeData
