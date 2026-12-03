import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_22 : check 22 (denominator 22) (weights 22) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 42 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_22
end MO121687.ThreeData
