import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_31 : check 31 (denominator 31) (weights 31) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 60 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_31
end MO121687.ThreeData
