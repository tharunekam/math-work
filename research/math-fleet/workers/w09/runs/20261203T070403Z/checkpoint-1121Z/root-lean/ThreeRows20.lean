import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_20 : check 20 (denominator 20) (weights 20) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 38 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_20
end MO121687.ThreeData
