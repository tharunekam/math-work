import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_23 : check 23 (denominator 23) (weights 23) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 44 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_23
end MO121687.ThreeData
