import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_37 : check 37 (denominator 37) (weights 37) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 72 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_37
end MO121687.ThreeData
