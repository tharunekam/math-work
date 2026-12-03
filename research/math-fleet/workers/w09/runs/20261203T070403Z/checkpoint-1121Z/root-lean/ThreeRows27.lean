import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_27 : check 27 (denominator 27) (weights 27) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 52 := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_27
end MO121687.ThreeData
