import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_31 : ThreeFalling.check 31 (denominator 31) (weights 31) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 60 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_31
end MO121687.ThreeData
