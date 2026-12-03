import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_37 : ThreeFalling.check 37 (denominator 37) (weights 37) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 72 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_37
end MO121687.ThreeData
