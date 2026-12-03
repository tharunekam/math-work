import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_27 : ThreeFalling.check 27 (denominator 27) (weights 27) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 52 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_27
end MO121687.ThreeData
