import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_38 : check 38 (denominator 38) (weights 38) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 74 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_38
end MO121687.ThreeData
