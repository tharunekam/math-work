import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_8 : check 8 (denominator 8) (weights 8) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 14 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_8
end MO121687.ThreeData
