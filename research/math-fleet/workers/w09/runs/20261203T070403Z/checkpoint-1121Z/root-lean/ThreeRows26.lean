import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_26 : check 26 (denominator 26) (weights 26) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 50 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_26
end MO121687.ThreeData
