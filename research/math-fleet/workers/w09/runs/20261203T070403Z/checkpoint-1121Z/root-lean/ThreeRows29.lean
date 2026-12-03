import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_29 : check 29 (denominator 29) (weights 29) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 56 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_29
end MO121687.ThreeData
