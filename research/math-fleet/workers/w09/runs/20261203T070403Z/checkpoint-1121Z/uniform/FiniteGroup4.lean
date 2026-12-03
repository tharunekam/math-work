import CoreResult
import Mathlib.Tactic.IntervalCases

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000


private theorem cap_4_2 : capCheck 4 2 3 3 = true := by decide +kernel
private theorem cap_4_3 : capCheck 4 3 3 3 = true := by decide +kernel
private theorem cap_4_4 : capCheck 4 4 3 3 = true := by decide +kernel
private theorem cap_4_5 : capCheck 4 5 3 3 = true := by decide +kernel
private theorem cap_4_6 : capCheck 4 6 3 3 = true := by decide +kernel
private theorem cap_4_7 : capCheck 4 7 3 3 = true := by decide +kernel
private theorem cap_4_8 : capCheck 4 8 3 3 = true := by decide +kernel
private theorem cap_4_9 : capCheck 4 9 3 3 = true := by decide +kernel
private theorem cap_4_10 : capCheck 4 10 3 3 = true := by decide +kernel
private theorem cap_4_11 : capCheck 4 11 3 3 = true := by decide +kernel
private theorem cap_4_12 : capCheck 4 12 3 3 = true := by decide +kernel
theorem caps_4 : CapOK 4 3 3 := by
  intro d hd htop
  change d ≤ 12 at htop
  interval_cases d
  · exact capCheck_sound cap_4_2
  · exact capCheck_sound cap_4_3
  · exact capCheck_sound cap_4_4
  · exact capCheck_sound cap_4_5
  · exact capCheck_sound cap_4_6
  · exact capCheck_sound cap_4_7
  · exact capCheck_sound cap_4_8
  · exact capCheck_sound cap_4_9
  · exact capCheck_sound cap_4_10
  · exact capCheck_sound cap_4_11
  · exact capCheck_sound cap_4_12


theorem cert_18_2 : coreCheck r018 2 = true := by decide +kernel
theorem cert_18_3 : coreCheck r018 3 = true := by decide +kernel
theorem cert_18_4 : coreCheck r018 4 = true := by decide +kernel
theorem cert_18_5 : coreCheck r018 5 = true := by decide +kernel
theorem cert_18_6 : coreCheck r018 6 = true := by decide +kernel
theorem cert_18_7 : coreCheck r018 7 = true := by decide +kernel
theorem cert_18_8 : coreCheck r018 8 = true := by decide +kernel
theorem cert_18_9 : coreCheck r018 9 = true := by decide +kernel
theorem cert_18_10 : coreCheck r018 10 = true := by decide +kernel
theorem cert_18_11 : coreCheck r018 11 = true := by decide +kernel
theorem cert_18_12 : coreCheck r018 12 = true := by decide +kernel
theorem result_18 : CoreResult r018 := by
  refine ⟨caps_4,?_⟩
  intro d hd htop
  change d ≤ 12 at htop
  interval_cases d
  · exact cert_18_2
  · exact cert_18_3
  · exact cert_18_4
  · exact cert_18_5
  · exact cert_18_6
  · exact cert_18_7
  · exact cert_18_8
  · exact cert_18_9
  · exact cert_18_10
  · exact cert_18_11
  · exact cert_18_12


theorem cert_19_2 : coreCheck r019 2 = true := by decide +kernel
theorem cert_19_3 : coreCheck r019 3 = true := by decide +kernel
theorem cert_19_4 : coreCheck r019 4 = true := by decide +kernel
theorem cert_19_5 : coreCheck r019 5 = true := by decide +kernel
theorem cert_19_6 : coreCheck r019 6 = true := by decide +kernel
theorem cert_19_7 : coreCheck r019 7 = true := by decide +kernel
theorem cert_19_8 : coreCheck r019 8 = true := by decide +kernel
theorem cert_19_9 : coreCheck r019 9 = true := by decide +kernel
theorem cert_19_10 : coreCheck r019 10 = true := by decide +kernel
theorem cert_19_11 : coreCheck r019 11 = true := by decide +kernel
theorem cert_19_12 : coreCheck r019 12 = true := by decide +kernel
theorem result_19 : CoreResult r019 := by
  refine ⟨caps_4,?_⟩
  intro d hd htop
  change d ≤ 12 at htop
  interval_cases d
  · exact cert_19_2
  · exact cert_19_3
  · exact cert_19_4
  · exact cert_19_5
  · exact cert_19_6
  · exact cert_19_7
  · exact cert_19_8
  · exact cert_19_9
  · exact cert_19_10
  · exact cert_19_11
  · exact cert_19_12


theorem cert_20_2 : coreCheck r020 2 = true := by decide +kernel
theorem cert_20_3 : coreCheck r020 3 = true := by decide +kernel
theorem cert_20_4 : coreCheck r020 4 = true := by decide +kernel
theorem cert_20_5 : coreCheck r020 5 = true := by decide +kernel
theorem cert_20_6 : coreCheck r020 6 = true := by decide +kernel
theorem cert_20_7 : coreCheck r020 7 = true := by decide +kernel
theorem cert_20_8 : coreCheck r020 8 = true := by decide +kernel
theorem cert_20_9 : coreCheck r020 9 = true := by decide +kernel
theorem cert_20_10 : coreCheck r020 10 = true := by decide +kernel
theorem cert_20_11 : coreCheck r020 11 = true := by decide +kernel
theorem cert_20_12 : coreCheck r020 12 = true := by decide +kernel
theorem result_20 : CoreResult r020 := by
  refine ⟨caps_4,?_⟩
  intro d hd htop
  change d ≤ 12 at htop
  interval_cases d
  · exact cert_20_2
  · exact cert_20_3
  · exact cert_20_4
  · exact cert_20_5
  · exact cert_20_6
  · exact cert_20_7
  · exact cert_20_8
  · exact cert_20_9
  · exact cert_20_10
  · exact cert_20_11
  · exact cert_20_12


theorem cert_21_2 : coreCheck r021 2 = true := by decide +kernel
theorem cert_21_3 : coreCheck r021 3 = true := by decide +kernel
theorem cert_21_4 : coreCheck r021 4 = true := by decide +kernel
theorem cert_21_5 : coreCheck r021 5 = true := by decide +kernel
theorem cert_21_6 : coreCheck r021 6 = true := by decide +kernel
theorem cert_21_7 : coreCheck r021 7 = true := by decide +kernel
theorem cert_21_8 : coreCheck r021 8 = true := by decide +kernel
theorem cert_21_9 : coreCheck r021 9 = true := by decide +kernel
theorem cert_21_10 : coreCheck r021 10 = true := by decide +kernel
theorem cert_21_11 : coreCheck r021 11 = true := by decide +kernel
theorem cert_21_12 : coreCheck r021 12 = true := by decide +kernel
theorem result_21 : CoreResult r021 := by
  refine ⟨caps_4,?_⟩
  intro d hd htop
  change d ≤ 12 at htop
  interval_cases d
  · exact cert_21_2
  · exact cert_21_3
  · exact cert_21_4
  · exact cert_21_5
  · exact cert_21_6
  · exact cert_21_7
  · exact cert_21_8
  · exact cert_21_9
  · exact cert_21_10
  · exact cert_21_11
  · exact cert_21_12


theorem cert_22_2 : coreCheck r022 2 = true := by decide +kernel
theorem cert_22_3 : coreCheck r022 3 = true := by decide +kernel
theorem cert_22_4 : coreCheck r022 4 = true := by decide +kernel
theorem cert_22_5 : coreCheck r022 5 = true := by decide +kernel
theorem cert_22_6 : coreCheck r022 6 = true := by decide +kernel
theorem cert_22_7 : coreCheck r022 7 = true := by decide +kernel
theorem cert_22_8 : coreCheck r022 8 = true := by decide +kernel
theorem cert_22_9 : coreCheck r022 9 = true := by decide +kernel
theorem cert_22_10 : coreCheck r022 10 = true := by decide +kernel
theorem cert_22_11 : coreCheck r022 11 = true := by decide +kernel
theorem cert_22_12 : coreCheck r022 12 = true := by decide +kernel
theorem result_22 : CoreResult r022 := by
  refine ⟨caps_4,?_⟩
  intro d hd htop
  change d ≤ 12 at htop
  interval_cases d
  · exact cert_22_2
  · exact cert_22_3
  · exact cert_22_4
  · exact cert_22_5
  · exact cert_22_6
  · exact cert_22_7
  · exact cert_22_8
  · exact cert_22_9
  · exact cert_22_10
  · exact cert_22_11
  · exact cert_22_12


theorem cert_23_2 : coreCheck r023 2 = true := by decide +kernel
theorem cert_23_3 : coreCheck r023 3 = true := by decide +kernel
theorem cert_23_4 : coreCheck r023 4 = true := by decide +kernel
theorem cert_23_5 : coreCheck r023 5 = true := by decide +kernel
theorem cert_23_6 : coreCheck r023 6 = true := by decide +kernel
theorem cert_23_7 : coreCheck r023 7 = true := by decide +kernel
theorem cert_23_8 : coreCheck r023 8 = true := by decide +kernel
theorem cert_23_9 : coreCheck r023 9 = true := by decide +kernel
theorem cert_23_10 : coreCheck r023 10 = true := by decide +kernel
theorem cert_23_11 : coreCheck r023 11 = true := by decide +kernel
theorem cert_23_12 : coreCheck r023 12 = true := by decide +kernel
theorem result_23 : CoreResult r023 := by
  refine ⟨caps_4,?_⟩
  intro d hd htop
  change d ≤ 12 at htop
  interval_cases d
  · exact cert_23_2
  · exact cert_23_3
  · exact cert_23_4
  · exact cert_23_5
  · exact cert_23_6
  · exact cert_23_7
  · exact cert_23_8
  · exact cert_23_9
  · exact cert_23_10
  · exact cert_23_11
  · exact cert_23_12

theorem results_g4 (i : ℕ) (hi : i < (recordsFor 4).size) : CoreResult (recordAt 4 i) := by
  change i < 6 at hi
  interval_cases i
  · exact result_18
  · exact result_19
  · exact result_20
  · exact result_21
  · exact result_22
  · exact result_23
end MO121687.FiniteGrid
