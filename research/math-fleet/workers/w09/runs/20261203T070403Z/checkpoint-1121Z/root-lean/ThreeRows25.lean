import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_25 : check 25 (denominator 25) (weights 25) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 48 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_25
end MO121687.ThreeData
