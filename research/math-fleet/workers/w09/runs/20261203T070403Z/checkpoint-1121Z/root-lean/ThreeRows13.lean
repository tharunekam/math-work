import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_13 : check 13 (denominator 13) (weights 13) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 24 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_13
end MO121687.ThreeData
