import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_14 : check 14 (denominator 14) (weights 14) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 26 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_14
end MO121687.ThreeData
