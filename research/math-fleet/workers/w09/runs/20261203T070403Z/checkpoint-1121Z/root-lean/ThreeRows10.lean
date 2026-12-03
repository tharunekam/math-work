import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_10 : check 10 (denominator 10) (weights 10) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 18 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_10
end MO121687.ThreeData
