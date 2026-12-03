import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_32 : check 32 (denominator 32) (weights 32) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 62 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_32
end MO121687.ThreeData
