import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_28 : check 28 (denominator 28) (weights 28) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 54 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_28
end MO121687.ThreeData
