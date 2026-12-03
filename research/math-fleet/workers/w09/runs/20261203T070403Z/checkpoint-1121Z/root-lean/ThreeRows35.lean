import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_35 : check 35 (denominator 35) (weights 35) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 68 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_35
end MO121687.ThreeData
