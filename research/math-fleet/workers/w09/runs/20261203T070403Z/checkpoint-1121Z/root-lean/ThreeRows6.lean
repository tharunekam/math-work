import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_6 : check 6 (denominator 6) (weights 6) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 10 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_6
end MO121687.ThreeData
