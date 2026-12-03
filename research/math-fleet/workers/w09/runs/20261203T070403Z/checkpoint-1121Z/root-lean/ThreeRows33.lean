import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_33 : check 33 (denominator 33) (weights 33) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 64 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_33
end MO121687.ThreeData
