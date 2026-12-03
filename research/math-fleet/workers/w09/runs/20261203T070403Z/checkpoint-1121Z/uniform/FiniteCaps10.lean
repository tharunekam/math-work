import CoreResult
import Mathlib.Tactic.IntervalCases

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000

private theorem cap_10_2 : capCheck 10 2 8 6 = true := by decide +kernel
private theorem cap_10_3 : capCheck 10 3 8 6 = true := by decide +kernel
private theorem cap_10_4 : capCheck 10 4 8 6 = true := by decide +kernel
private theorem cap_10_5 : capCheck 10 5 8 6 = true := by decide +kernel
private theorem cap_10_6 : capCheck 10 6 8 6 = true := by decide +kernel
private theorem cap_10_7 : capCheck 10 7 8 6 = true := by decide +kernel
private theorem cap_10_8 : capCheck 10 8 8 6 = true := by decide +kernel
private theorem cap_10_9 : capCheck 10 9 8 6 = true := by decide +kernel
private theorem cap_10_10 : capCheck 10 10 8 6 = true := by decide +kernel
private theorem cap_10_11 : capCheck 10 11 8 6 = true := by decide +kernel
private theorem cap_10_12 : capCheck 10 12 8 6 = true := by decide +kernel
private theorem cap_10_13 : capCheck 10 13 8 6 = true := by decide +kernel
private theorem cap_10_14 : capCheck 10 14 8 6 = true := by decide +kernel
private theorem cap_10_15 : capCheck 10 15 8 6 = true := by decide +kernel
private theorem cap_10_16 : capCheck 10 16 8 6 = true := by decide +kernel
private theorem cap_10_17 : capCheck 10 17 8 6 = true := by decide +kernel
private theorem cap_10_18 : capCheck 10 18 8 6 = true := by decide +kernel
private theorem cap_10_19 : capCheck 10 19 8 6 = true := by decide +kernel
private theorem cap_10_20 : capCheck 10 20 8 6 = true := by decide +kernel
private theorem cap_10_21 : capCheck 10 21 8 6 = true := by decide +kernel
private theorem cap_10_22 : capCheck 10 22 8 6 = true := by decide +kernel
private theorem cap_10_23 : capCheck 10 23 8 6 = true := by decide +kernel
private theorem cap_10_24 : capCheck 10 24 8 6 = true := by decide +kernel
private theorem cap_10_25 : capCheck 10 25 8 6 = true := by decide +kernel
private theorem cap_10_26 : capCheck 10 26 8 6 = true := by decide +kernel
private theorem cap_10_27 : capCheck 10 27 8 6 = true := by decide +kernel
private theorem cap_10_28 : capCheck 10 28 8 6 = true := by decide +kernel
private theorem cap_10_29 : capCheck 10 29 8 6 = true := by decide +kernel
private theorem cap_10_30 : capCheck 10 30 8 6 = true := by decide +kernel
theorem caps_10 : CapOK 10 8 6 := by
  intro d hd htop
  change d ≤ 30 at htop
  interval_cases d
  · exact capCheck_sound cap_10_2
  · exact capCheck_sound cap_10_3
  · exact capCheck_sound cap_10_4
  · exact capCheck_sound cap_10_5
  · exact capCheck_sound cap_10_6
  · exact capCheck_sound cap_10_7
  · exact capCheck_sound cap_10_8
  · exact capCheck_sound cap_10_9
  · exact capCheck_sound cap_10_10
  · exact capCheck_sound cap_10_11
  · exact capCheck_sound cap_10_12
  · exact capCheck_sound cap_10_13
  · exact capCheck_sound cap_10_14
  · exact capCheck_sound cap_10_15
  · exact capCheck_sound cap_10_16
  · exact capCheck_sound cap_10_17
  · exact capCheck_sound cap_10_18
  · exact capCheck_sound cap_10_19
  · exact capCheck_sound cap_10_20
  · exact capCheck_sound cap_10_21
  · exact capCheck_sound cap_10_22
  · exact capCheck_sound cap_10_23
  · exact capCheck_sound cap_10_24
  · exact capCheck_sound cap_10_25
  · exact capCheck_sound cap_10_26
  · exact capCheck_sound cap_10_27
  · exact capCheck_sound cap_10_28
  · exact capCheck_sound cap_10_29
  · exact capCheck_sound cap_10_30
end MO121687.FiniteGrid
