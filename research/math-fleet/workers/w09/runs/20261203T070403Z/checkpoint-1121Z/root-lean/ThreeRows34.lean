import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_34 : check 34 (denominator 34) (weights 34) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 66 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_34
end MO121687.ThreeData
