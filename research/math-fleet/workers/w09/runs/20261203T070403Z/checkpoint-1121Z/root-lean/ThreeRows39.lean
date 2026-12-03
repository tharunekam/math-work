import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_39 : check 39 (denominator 39) (weights 39) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 76 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_39
end MO121687.ThreeData
