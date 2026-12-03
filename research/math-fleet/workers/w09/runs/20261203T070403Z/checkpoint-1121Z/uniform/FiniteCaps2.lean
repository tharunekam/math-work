import CoreResult
import Mathlib.Tactic.IntervalCases

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000

private theorem cap_2_2 : capCheck 2 2 1 1 = true := by decide +kernel
private theorem cap_2_3 : capCheck 2 3 1 1 = true := by decide +kernel
private theorem cap_2_4 : capCheck 2 4 1 1 = true := by decide +kernel
private theorem cap_2_5 : capCheck 2 5 1 1 = true := by decide +kernel
private theorem cap_2_6 : capCheck 2 6 1 1 = true := by decide +kernel
theorem caps_2 : CapOK 2 1 1 := by
  intro d hd htop
  change d ≤ 6 at htop
  interval_cases d
  · exact capCheck_sound cap_2_2
  · exact capCheck_sound cap_2_3
  · exact capCheck_sound cap_2_4
  · exact capCheck_sound cap_2_5
  · exact capCheck_sound cap_2_6
end MO121687.FiniteGrid
