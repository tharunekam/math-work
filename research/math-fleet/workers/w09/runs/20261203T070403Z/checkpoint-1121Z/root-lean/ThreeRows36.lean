import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_36 : check 36 (denominator 36) (weights 36) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 70 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_36
end MO121687.ThreeData
