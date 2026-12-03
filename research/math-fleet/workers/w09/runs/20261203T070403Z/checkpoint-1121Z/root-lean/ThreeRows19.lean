import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_19 : check 19 (denominator 19) (weights 19) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 36 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_19
end MO121687.ThreeData
