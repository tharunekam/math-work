import CoreResult
import Mathlib.Tactic.IntervalCases

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000


private theorem cap_3_2 : capCheck 3 2 2 2 = true := by decide +kernel
private theorem cap_3_3 : capCheck 3 3 2 2 = true := by decide +kernel
private theorem cap_3_4 : capCheck 3 4 2 2 = true := by decide +kernel
private theorem cap_3_5 : capCheck 3 5 2 2 = true := by decide +kernel
private theorem cap_3_6 : capCheck 3 6 2 2 = true := by decide +kernel
private theorem cap_3_7 : capCheck 3 7 2 2 = true := by decide +kernel
private theorem cap_3_8 : capCheck 3 8 2 2 = true := by decide +kernel
private theorem cap_3_9 : capCheck 3 9 2 2 = true := by decide +kernel
theorem caps_3 : CapOK 3 2 2 := by
  intro d hd htop
  change d ≤ 9 at htop
  interval_cases d
  · exact capCheck_sound cap_3_2
  · exact capCheck_sound cap_3_3
  · exact capCheck_sound cap_3_4
  · exact capCheck_sound cap_3_5
  · exact capCheck_sound cap_3_6
  · exact capCheck_sound cap_3_7
  · exact capCheck_sound cap_3_8
  · exact capCheck_sound cap_3_9


theorem cert_9_2 : coreCheck r009 2 = true := by decide +kernel
theorem cert_9_3 : coreCheck r009 3 = true := by decide +kernel
theorem cert_9_4 : coreCheck r009 4 = true := by decide +kernel
theorem cert_9_5 : coreCheck r009 5 = true := by decide +kernel
theorem cert_9_6 : coreCheck r009 6 = true := by decide +kernel
theorem cert_9_7 : coreCheck r009 7 = true := by decide +kernel
theorem cert_9_8 : coreCheck r009 8 = true := by decide +kernel
theorem cert_9_9 : coreCheck r009 9 = true := by decide +kernel
theorem result_9 : CoreResult r009 := by
  refine ⟨caps_3,?_⟩
  intro d hd htop
  change d ≤ 9 at htop
  interval_cases d
  · exact cert_9_2
  · exact cert_9_3
  · exact cert_9_4
  · exact cert_9_5
  · exact cert_9_6
  · exact cert_9_7
  · exact cert_9_8
  · exact cert_9_9


theorem cert_10_2 : coreCheck r010 2 = true := by decide +kernel
theorem cert_10_3 : coreCheck r010 3 = true := by decide +kernel
theorem cert_10_4 : coreCheck r010 4 = true := by decide +kernel
theorem cert_10_5 : coreCheck r010 5 = true := by decide +kernel
theorem cert_10_6 : coreCheck r010 6 = true := by decide +kernel
theorem cert_10_7 : coreCheck r010 7 = true := by decide +kernel
theorem cert_10_8 : coreCheck r010 8 = true := by decide +kernel
theorem cert_10_9 : coreCheck r010 9 = true := by decide +kernel
theorem result_10 : CoreResult r010 := by
  refine ⟨caps_3,?_⟩
  intro d hd htop
  change d ≤ 9 at htop
  interval_cases d
  · exact cert_10_2
  · exact cert_10_3
  · exact cert_10_4
  · exact cert_10_5
  · exact cert_10_6
  · exact cert_10_7
  · exact cert_10_8
  · exact cert_10_9


theorem cert_11_2 : coreCheck r011 2 = true := by decide +kernel
theorem cert_11_3 : coreCheck r011 3 = true := by decide +kernel
theorem cert_11_4 : coreCheck r011 4 = true := by decide +kernel
theorem cert_11_5 : coreCheck r011 5 = true := by decide +kernel
theorem cert_11_6 : coreCheck r011 6 = true := by decide +kernel
theorem cert_11_7 : coreCheck r011 7 = true := by decide +kernel
theorem cert_11_8 : coreCheck r011 8 = true := by decide +kernel
theorem cert_11_9 : coreCheck r011 9 = true := by decide +kernel
theorem result_11 : CoreResult r011 := by
  refine ⟨caps_3,?_⟩
  intro d hd htop
  change d ≤ 9 at htop
  interval_cases d
  · exact cert_11_2
  · exact cert_11_3
  · exact cert_11_4
  · exact cert_11_5
  · exact cert_11_6
  · exact cert_11_7
  · exact cert_11_8
  · exact cert_11_9


theorem cert_12_2 : coreCheck r012 2 = true := by decide +kernel
theorem cert_12_3 : coreCheck r012 3 = true := by decide +kernel
theorem cert_12_4 : coreCheck r012 4 = true := by decide +kernel
theorem cert_12_5 : coreCheck r012 5 = true := by decide +kernel
theorem cert_12_6 : coreCheck r012 6 = true := by decide +kernel
theorem cert_12_7 : coreCheck r012 7 = true := by decide +kernel
theorem cert_12_8 : coreCheck r012 8 = true := by decide +kernel
theorem cert_12_9 : coreCheck r012 9 = true := by decide +kernel
theorem result_12 : CoreResult r012 := by
  refine ⟨caps_3,?_⟩
  intro d hd htop
  change d ≤ 9 at htop
  interval_cases d
  · exact cert_12_2
  · exact cert_12_3
  · exact cert_12_4
  · exact cert_12_5
  · exact cert_12_6
  · exact cert_12_7
  · exact cert_12_8
  · exact cert_12_9


theorem cert_13_2 : coreCheck r013 2 = true := by decide +kernel
theorem cert_13_3 : coreCheck r013 3 = true := by decide +kernel
theorem cert_13_4 : coreCheck r013 4 = true := by decide +kernel
theorem cert_13_5 : coreCheck r013 5 = true := by decide +kernel
theorem cert_13_6 : coreCheck r013 6 = true := by decide +kernel
theorem cert_13_7 : coreCheck r013 7 = true := by decide +kernel
theorem cert_13_8 : coreCheck r013 8 = true := by decide +kernel
theorem cert_13_9 : coreCheck r013 9 = true := by decide +kernel
theorem result_13 : CoreResult r013 := by
  refine ⟨caps_3,?_⟩
  intro d hd htop
  change d ≤ 9 at htop
  interval_cases d
  · exact cert_13_2
  · exact cert_13_3
  · exact cert_13_4
  · exact cert_13_5
  · exact cert_13_6
  · exact cert_13_7
  · exact cert_13_8
  · exact cert_13_9


theorem cert_14_2 : coreCheck r014 2 = true := by decide +kernel
theorem cert_14_3 : coreCheck r014 3 = true := by decide +kernel
theorem cert_14_4 : coreCheck r014 4 = true := by decide +kernel
theorem cert_14_5 : coreCheck r014 5 = true := by decide +kernel
theorem cert_14_6 : coreCheck r014 6 = true := by decide +kernel
theorem cert_14_7 : coreCheck r014 7 = true := by decide +kernel
theorem cert_14_8 : coreCheck r014 8 = true := by decide +kernel
theorem cert_14_9 : coreCheck r014 9 = true := by decide +kernel
theorem result_14 : CoreResult r014 := by
  refine ⟨caps_3,?_⟩
  intro d hd htop
  change d ≤ 9 at htop
  interval_cases d
  · exact cert_14_2
  · exact cert_14_3
  · exact cert_14_4
  · exact cert_14_5
  · exact cert_14_6
  · exact cert_14_7
  · exact cert_14_8
  · exact cert_14_9


theorem cert_15_2 : coreCheck r015 2 = true := by decide +kernel
theorem cert_15_3 : coreCheck r015 3 = true := by decide +kernel
theorem cert_15_4 : coreCheck r015 4 = true := by decide +kernel
theorem cert_15_5 : coreCheck r015 5 = true := by decide +kernel
theorem cert_15_6 : coreCheck r015 6 = true := by decide +kernel
theorem cert_15_7 : coreCheck r015 7 = true := by decide +kernel
theorem cert_15_8 : coreCheck r015 8 = true := by decide +kernel
theorem cert_15_9 : coreCheck r015 9 = true := by decide +kernel
theorem result_15 : CoreResult r015 := by
  refine ⟨caps_3,?_⟩
  intro d hd htop
  change d ≤ 9 at htop
  interval_cases d
  · exact cert_15_2
  · exact cert_15_3
  · exact cert_15_4
  · exact cert_15_5
  · exact cert_15_6
  · exact cert_15_7
  · exact cert_15_8
  · exact cert_15_9


theorem cert_16_2 : coreCheck r016 2 = true := by decide +kernel
theorem cert_16_3 : coreCheck r016 3 = true := by decide +kernel
theorem cert_16_4 : coreCheck r016 4 = true := by decide +kernel
theorem cert_16_5 : coreCheck r016 5 = true := by decide +kernel
theorem cert_16_6 : coreCheck r016 6 = true := by decide +kernel
theorem cert_16_7 : coreCheck r016 7 = true := by decide +kernel
theorem cert_16_8 : coreCheck r016 8 = true := by decide +kernel
theorem cert_16_9 : coreCheck r016 9 = true := by decide +kernel
theorem result_16 : CoreResult r016 := by
  refine ⟨caps_3,?_⟩
  intro d hd htop
  change d ≤ 9 at htop
  interval_cases d
  · exact cert_16_2
  · exact cert_16_3
  · exact cert_16_4
  · exact cert_16_5
  · exact cert_16_6
  · exact cert_16_7
  · exact cert_16_8
  · exact cert_16_9


theorem cert_17_2 : coreCheck r017 2 = true := by decide +kernel
theorem cert_17_3 : coreCheck r017 3 = true := by decide +kernel
theorem cert_17_4 : coreCheck r017 4 = true := by decide +kernel
theorem cert_17_5 : coreCheck r017 5 = true := by decide +kernel
theorem cert_17_6 : coreCheck r017 6 = true := by decide +kernel
theorem cert_17_7 : coreCheck r017 7 = true := by decide +kernel
theorem cert_17_8 : coreCheck r017 8 = true := by decide +kernel
theorem cert_17_9 : coreCheck r017 9 = true := by decide +kernel
theorem result_17 : CoreResult r017 := by
  refine ⟨caps_3,?_⟩
  intro d hd htop
  change d ≤ 9 at htop
  interval_cases d
  · exact cert_17_2
  · exact cert_17_3
  · exact cert_17_4
  · exact cert_17_5
  · exact cert_17_6
  · exact cert_17_7
  · exact cert_17_8
  · exact cert_17_9

theorem results_g3 (i : ℕ) (hi : i < (recordsFor 3).size) : CoreResult (recordAt 3 i) := by
  change i < 9 at hi
  interval_cases i
  · exact result_9
  · exact result_10
  · exact result_11
  · exact result_12
  · exact result_13
  · exact result_14
  · exact result_15
  · exact result_16
  · exact result_17
end MO121687.FiniteGrid
