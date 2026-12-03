import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_7 : check 7 (denominator 7) (weights 7) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 12 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_7
end MO121687.ThreeData
