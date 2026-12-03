import CoreResult
import Mathlib.Tactic.IntervalCases

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000


private theorem cap_7_2 : capCheck 7 2 5 4 = true := by decide +kernel
private theorem cap_7_3 : capCheck 7 3 5 4 = true := by decide +kernel
private theorem cap_7_4 : capCheck 7 4 5 4 = true := by decide +kernel
private theorem cap_7_5 : capCheck 7 5 5 4 = true := by decide +kernel
private theorem cap_7_6 : capCheck 7 6 5 4 = true := by decide +kernel
private theorem cap_7_7 : capCheck 7 7 5 4 = true := by decide +kernel
private theorem cap_7_8 : capCheck 7 8 5 4 = true := by decide +kernel
private theorem cap_7_9 : capCheck 7 9 5 4 = true := by decide +kernel
private theorem cap_7_10 : capCheck 7 10 5 4 = true := by decide +kernel
private theorem cap_7_11 : capCheck 7 11 5 4 = true := by decide +kernel
private theorem cap_7_12 : capCheck 7 12 5 4 = true := by decide +kernel
private theorem cap_7_13 : capCheck 7 13 5 4 = true := by decide +kernel
private theorem cap_7_14 : capCheck 7 14 5 4 = true := by decide +kernel
private theorem cap_7_15 : capCheck 7 15 5 4 = true := by decide +kernel
private theorem cap_7_16 : capCheck 7 16 5 4 = true := by decide +kernel
private theorem cap_7_17 : capCheck 7 17 5 4 = true := by decide +kernel
private theorem cap_7_18 : capCheck 7 18 5 4 = true := by decide +kernel
private theorem cap_7_19 : capCheck 7 19 5 4 = true := by decide +kernel
private theorem cap_7_20 : capCheck 7 20 5 4 = true := by decide +kernel
private theorem cap_7_21 : capCheck 7 21 5 4 = true := by decide +kernel
theorem caps_7 : CapOK 7 5 4 := by
  intro d hd htop
  change d ≤ 21 at htop
  interval_cases d
  · exact capCheck_sound cap_7_2
  · exact capCheck_sound cap_7_3
  · exact capCheck_sound cap_7_4
  · exact capCheck_sound cap_7_5
  · exact capCheck_sound cap_7_6
  · exact capCheck_sound cap_7_7
  · exact capCheck_sound cap_7_8
  · exact capCheck_sound cap_7_9
  · exact capCheck_sound cap_7_10
  · exact capCheck_sound cap_7_11
  · exact capCheck_sound cap_7_12
  · exact capCheck_sound cap_7_13
  · exact capCheck_sound cap_7_14
  · exact capCheck_sound cap_7_15
  · exact capCheck_sound cap_7_16
  · exact capCheck_sound cap_7_17
  · exact capCheck_sound cap_7_18
  · exact capCheck_sound cap_7_19
  · exact capCheck_sound cap_7_20
  · exact capCheck_sound cap_7_21


theorem cert_36_2 : coreCheck r036 2 = true := by decide +kernel
theorem cert_36_3 : coreCheck r036 3 = true := by decide +kernel
theorem cert_36_4 : coreCheck r036 4 = true := by decide +kernel
theorem cert_36_5 : coreCheck r036 5 = true := by decide +kernel
theorem cert_36_6 : coreCheck r036 6 = true := by decide +kernel
theorem cert_36_7 : coreCheck r036 7 = true := by decide +kernel
theorem cert_36_8 : coreCheck r036 8 = true := by decide +kernel
theorem cert_36_9 : coreCheck r036 9 = true := by decide +kernel
theorem cert_36_10 : coreCheck r036 10 = true := by decide +kernel
theorem cert_36_11 : coreCheck r036 11 = true := by decide +kernel
theorem cert_36_12 : coreCheck r036 12 = true := by decide +kernel
theorem cert_36_13 : coreCheck r036 13 = true := by decide +kernel
theorem cert_36_14 : coreCheck r036 14 = true := by decide +kernel
theorem cert_36_15 : coreCheck r036 15 = true := by decide +kernel
theorem cert_36_16 : coreCheck r036 16 = true := by decide +kernel
theorem cert_36_17 : coreCheck r036 17 = true := by decide +kernel
theorem cert_36_18 : coreCheck r036 18 = true := by decide +kernel
theorem cert_36_19 : coreCheck r036 19 = true := by decide +kernel
theorem cert_36_20 : coreCheck r036 20 = true := by decide +kernel
theorem cert_36_21 : coreCheck r036 21 = true := by decide +kernel
theorem result_36 : CoreResult r036 := by
  refine ⟨caps_7,?_⟩
  intro d hd htop
  change d ≤ 21 at htop
  interval_cases d
  · exact cert_36_2
  · exact cert_36_3
  · exact cert_36_4
  · exact cert_36_5
  · exact cert_36_6
  · exact cert_36_7
  · exact cert_36_8
  · exact cert_36_9
  · exact cert_36_10
  · exact cert_36_11
  · exact cert_36_12
  · exact cert_36_13
  · exact cert_36_14
  · exact cert_36_15
  · exact cert_36_16
  · exact cert_36_17
  · exact cert_36_18
  · exact cert_36_19
  · exact cert_36_20
  · exact cert_36_21


theorem cert_37_2 : coreCheck r037 2 = true := by decide +kernel
theorem cert_37_3 : coreCheck r037 3 = true := by decide +kernel
theorem cert_37_4 : coreCheck r037 4 = true := by decide +kernel
theorem cert_37_5 : coreCheck r037 5 = true := by decide +kernel
theorem cert_37_6 : coreCheck r037 6 = true := by decide +kernel
theorem cert_37_7 : coreCheck r037 7 = true := by decide +kernel
theorem cert_37_8 : coreCheck r037 8 = true := by decide +kernel
theorem cert_37_9 : coreCheck r037 9 = true := by decide +kernel
theorem cert_37_10 : coreCheck r037 10 = true := by decide +kernel
theorem cert_37_11 : coreCheck r037 11 = true := by decide +kernel
theorem cert_37_12 : coreCheck r037 12 = true := by decide +kernel
theorem cert_37_13 : coreCheck r037 13 = true := by decide +kernel
theorem cert_37_14 : coreCheck r037 14 = true := by decide +kernel
theorem cert_37_15 : coreCheck r037 15 = true := by decide +kernel
theorem cert_37_16 : coreCheck r037 16 = true := by decide +kernel
theorem cert_37_17 : coreCheck r037 17 = true := by decide +kernel
theorem cert_37_18 : coreCheck r037 18 = true := by decide +kernel
theorem cert_37_19 : coreCheck r037 19 = true := by decide +kernel
theorem cert_37_20 : coreCheck r037 20 = true := by decide +kernel
theorem cert_37_21 : coreCheck r037 21 = true := by decide +kernel
theorem result_37 : CoreResult r037 := by
  refine ⟨caps_7,?_⟩
  intro d hd htop
  change d ≤ 21 at htop
  interval_cases d
  · exact cert_37_2
  · exact cert_37_3
  · exact cert_37_4
  · exact cert_37_5
  · exact cert_37_6
  · exact cert_37_7
  · exact cert_37_8
  · exact cert_37_9
  · exact cert_37_10
  · exact cert_37_11
  · exact cert_37_12
  · exact cert_37_13
  · exact cert_37_14
  · exact cert_37_15
  · exact cert_37_16
  · exact cert_37_17
  · exact cert_37_18
  · exact cert_37_19
  · exact cert_37_20
  · exact cert_37_21


theorem cert_38_2 : coreCheck r038 2 = true := by decide +kernel
theorem cert_38_3 : coreCheck r038 3 = true := by decide +kernel
theorem cert_38_4 : coreCheck r038 4 = true := by decide +kernel
theorem cert_38_5 : coreCheck r038 5 = true := by decide +kernel
theorem cert_38_6 : coreCheck r038 6 = true := by decide +kernel
theorem cert_38_7 : coreCheck r038 7 = true := by decide +kernel
theorem cert_38_8 : coreCheck r038 8 = true := by decide +kernel
theorem cert_38_9 : coreCheck r038 9 = true := by decide +kernel
theorem cert_38_10 : coreCheck r038 10 = true := by decide +kernel
theorem cert_38_11 : coreCheck r038 11 = true := by decide +kernel
theorem cert_38_12 : coreCheck r038 12 = true := by decide +kernel
theorem cert_38_13 : coreCheck r038 13 = true := by decide +kernel
theorem cert_38_14 : coreCheck r038 14 = true := by decide +kernel
theorem cert_38_15 : coreCheck r038 15 = true := by decide +kernel
theorem cert_38_16 : coreCheck r038 16 = true := by decide +kernel
theorem cert_38_17 : coreCheck r038 17 = true := by decide +kernel
theorem cert_38_18 : coreCheck r038 18 = true := by decide +kernel
theorem cert_38_19 : coreCheck r038 19 = true := by decide +kernel
theorem cert_38_20 : coreCheck r038 20 = true := by decide +kernel
theorem cert_38_21 : coreCheck r038 21 = true := by decide +kernel
theorem result_38 : CoreResult r038 := by
  refine ⟨caps_7,?_⟩
  intro d hd htop
  change d ≤ 21 at htop
  interval_cases d
  · exact cert_38_2
  · exact cert_38_3
  · exact cert_38_4
  · exact cert_38_5
  · exact cert_38_6
  · exact cert_38_7
  · exact cert_38_8
  · exact cert_38_9
  · exact cert_38_10
  · exact cert_38_11
  · exact cert_38_12
  · exact cert_38_13
  · exact cert_38_14
  · exact cert_38_15
  · exact cert_38_16
  · exact cert_38_17
  · exact cert_38_18
  · exact cert_38_19
  · exact cert_38_20
  · exact cert_38_21


theorem cert_39_2 : coreCheck r039 2 = true := by decide +kernel
theorem cert_39_3 : coreCheck r039 3 = true := by decide +kernel
theorem cert_39_4 : coreCheck r039 4 = true := by decide +kernel
theorem cert_39_5 : coreCheck r039 5 = true := by decide +kernel
theorem cert_39_6 : coreCheck r039 6 = true := by decide +kernel
theorem cert_39_7 : coreCheck r039 7 = true := by decide +kernel
theorem cert_39_8 : coreCheck r039 8 = true := by decide +kernel
theorem cert_39_9 : coreCheck r039 9 = true := by decide +kernel
theorem cert_39_10 : coreCheck r039 10 = true := by decide +kernel
theorem cert_39_11 : coreCheck r039 11 = true := by decide +kernel
theorem cert_39_12 : coreCheck r039 12 = true := by decide +kernel
theorem cert_39_13 : coreCheck r039 13 = true := by decide +kernel
theorem cert_39_14 : coreCheck r039 14 = true := by decide +kernel
theorem cert_39_15 : coreCheck r039 15 = true := by decide +kernel
theorem cert_39_16 : coreCheck r039 16 = true := by decide +kernel
theorem cert_39_17 : coreCheck r039 17 = true := by decide +kernel
theorem cert_39_18 : coreCheck r039 18 = true := by decide +kernel
theorem cert_39_19 : coreCheck r039 19 = true := by decide +kernel
theorem cert_39_20 : coreCheck r039 20 = true := by decide +kernel
theorem cert_39_21 : coreCheck r039 21 = true := by decide +kernel
theorem result_39 : CoreResult r039 := by
  refine ⟨caps_7,?_⟩
  intro d hd htop
  change d ≤ 21 at htop
  interval_cases d
  · exact cert_39_2
  · exact cert_39_3
  · exact cert_39_4
  · exact cert_39_5
  · exact cert_39_6
  · exact cert_39_7
  · exact cert_39_8
  · exact cert_39_9
  · exact cert_39_10
  · exact cert_39_11
  · exact cert_39_12
  · exact cert_39_13
  · exact cert_39_14
  · exact cert_39_15
  · exact cert_39_16
  · exact cert_39_17
  · exact cert_39_18
  · exact cert_39_19
  · exact cert_39_20
  · exact cert_39_21


theorem cert_40_2 : coreCheck r040 2 = true := by decide +kernel
theorem cert_40_3 : coreCheck r040 3 = true := by decide +kernel
theorem cert_40_4 : coreCheck r040 4 = true := by decide +kernel
theorem cert_40_5 : coreCheck r040 5 = true := by decide +kernel
theorem cert_40_6 : coreCheck r040 6 = true := by decide +kernel
theorem cert_40_7 : coreCheck r040 7 = true := by decide +kernel
theorem cert_40_8 : coreCheck r040 8 = true := by decide +kernel
theorem cert_40_9 : coreCheck r040 9 = true := by decide +kernel
theorem cert_40_10 : coreCheck r040 10 = true := by decide +kernel
theorem cert_40_11 : coreCheck r040 11 = true := by decide +kernel
theorem cert_40_12 : coreCheck r040 12 = true := by decide +kernel
theorem cert_40_13 : coreCheck r040 13 = true := by decide +kernel
theorem cert_40_14 : coreCheck r040 14 = true := by decide +kernel
theorem cert_40_15 : coreCheck r040 15 = true := by decide +kernel
theorem cert_40_16 : coreCheck r040 16 = true := by decide +kernel
theorem cert_40_17 : coreCheck r040 17 = true := by decide +kernel
theorem cert_40_18 : coreCheck r040 18 = true := by decide +kernel
theorem cert_40_19 : coreCheck r040 19 = true := by decide +kernel
theorem cert_40_20 : coreCheck r040 20 = true := by decide +kernel
theorem cert_40_21 : coreCheck r040 21 = true := by decide +kernel
theorem result_40 : CoreResult r040 := by
  refine ⟨caps_7,?_⟩
  intro d hd htop
  change d ≤ 21 at htop
  interval_cases d
  · exact cert_40_2
  · exact cert_40_3
  · exact cert_40_4
  · exact cert_40_5
  · exact cert_40_6
  · exact cert_40_7
  · exact cert_40_8
  · exact cert_40_9
  · exact cert_40_10
  · exact cert_40_11
  · exact cert_40_12
  · exact cert_40_13
  · exact cert_40_14
  · exact cert_40_15
  · exact cert_40_16
  · exact cert_40_17
  · exact cert_40_18
  · exact cert_40_19
  · exact cert_40_20
  · exact cert_40_21


theorem cert_41_2 : coreCheck r041 2 = true := by decide +kernel
theorem cert_41_3 : coreCheck r041 3 = true := by decide +kernel
theorem cert_41_4 : coreCheck r041 4 = true := by decide +kernel
theorem cert_41_5 : coreCheck r041 5 = true := by decide +kernel
theorem cert_41_6 : coreCheck r041 6 = true := by decide +kernel
theorem cert_41_7 : coreCheck r041 7 = true := by decide +kernel
theorem cert_41_8 : coreCheck r041 8 = true := by decide +kernel
theorem cert_41_9 : coreCheck r041 9 = true := by decide +kernel
theorem cert_41_10 : coreCheck r041 10 = true := by decide +kernel
theorem cert_41_11 : coreCheck r041 11 = true := by decide +kernel
theorem cert_41_12 : coreCheck r041 12 = true := by decide +kernel
theorem cert_41_13 : coreCheck r041 13 = true := by decide +kernel
theorem cert_41_14 : coreCheck r041 14 = true := by decide +kernel
theorem cert_41_15 : coreCheck r041 15 = true := by decide +kernel
theorem cert_41_16 : coreCheck r041 16 = true := by decide +kernel
theorem cert_41_17 : coreCheck r041 17 = true := by decide +kernel
theorem cert_41_18 : coreCheck r041 18 = true := by decide +kernel
theorem cert_41_19 : coreCheck r041 19 = true := by decide +kernel
theorem cert_41_20 : coreCheck r041 20 = true := by decide +kernel
theorem cert_41_21 : coreCheck r041 21 = true := by decide +kernel
theorem result_41 : CoreResult r041 := by
  refine ⟨caps_7,?_⟩
  intro d hd htop
  change d ≤ 21 at htop
  interval_cases d
  · exact cert_41_2
  · exact cert_41_3
  · exact cert_41_4
  · exact cert_41_5
  · exact cert_41_6
  · exact cert_41_7
  · exact cert_41_8
  · exact cert_41_9
  · exact cert_41_10
  · exact cert_41_11
  · exact cert_41_12
  · exact cert_41_13
  · exact cert_41_14
  · exact cert_41_15
  · exact cert_41_16
  · exact cert_41_17
  · exact cert_41_18
  · exact cert_41_19
  · exact cert_41_20
  · exact cert_41_21

theorem results_g7 (i : ℕ) (hi : i < (recordsFor 7).size) : CoreResult (recordAt 7 i) := by
  change i < 6 at hi
  interval_cases i
  · exact result_36
  · exact result_37
  · exact result_38
  · exact result_39
  · exact result_40
  · exact result_41
end MO121687.FiniteGrid
