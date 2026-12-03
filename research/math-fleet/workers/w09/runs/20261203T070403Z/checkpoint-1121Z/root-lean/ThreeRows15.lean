import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_15 : check 15 (denominator 15) (weights 15) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 28 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_15
end MO121687.ThreeData
