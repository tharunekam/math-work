import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_24 : ThreeFalling.check 24 (denominator 24) (weights 24) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 46 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_24
end MO121687.ThreeData
