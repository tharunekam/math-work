import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_9 : check 9 (denominator 9) (weights 9) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 16 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_9
end MO121687.ThreeData
