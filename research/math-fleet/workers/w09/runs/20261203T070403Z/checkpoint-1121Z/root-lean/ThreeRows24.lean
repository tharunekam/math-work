import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_24 : check 24 (denominator 24) (weights 24) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 46 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_24
end MO121687.ThreeData
