import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_18 : check 18 (denominator 18) (weights 18) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 34 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_18
end MO121687.ThreeData
