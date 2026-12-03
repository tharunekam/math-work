import CoreResult
import Mathlib.Tactic.IntervalCases

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000


private theorem cap_6_2 : capCheck 6 2 5 4 = true := by decide +kernel
private theorem cap_6_3 : capCheck 6 3 5 4 = true := by decide +kernel
private theorem cap_6_4 : capCheck 6 4 5 4 = true := by decide +kernel
private theorem cap_6_5 : capCheck 6 5 5 4 = true := by decide +kernel
private theorem cap_6_6 : capCheck 6 6 5 4 = true := by decide +kernel
private theorem cap_6_7 : capCheck 6 7 5 4 = true := by decide +kernel
private theorem cap_6_8 : capCheck 6 8 5 4 = true := by decide +kernel
private theorem cap_6_9 : capCheck 6 9 5 4 = true := by decide +kernel
private theorem cap_6_10 : capCheck 6 10 5 4 = true := by decide +kernel
private theorem cap_6_11 : capCheck 6 11 5 4 = true := by decide +kernel
private theorem cap_6_12 : capCheck 6 12 5 4 = true := by decide +kernel
private theorem cap_6_13 : capCheck 6 13 5 4 = true := by decide +kernel
private theorem cap_6_14 : capCheck 6 14 5 4 = true := by decide +kernel
private theorem cap_6_15 : capCheck 6 15 5 4 = true := by decide +kernel
private theorem cap_6_16 : capCheck 6 16 5 4 = true := by decide +kernel
private theorem cap_6_17 : capCheck 6 17 5 4 = true := by decide +kernel
private theorem cap_6_18 : capCheck 6 18 5 4 = true := by decide +kernel
theorem caps_6 : CapOK 6 5 4 := by
  intro d hd htop
  change d ≤ 18 at htop
  interval_cases d
  · exact capCheck_sound cap_6_2
  · exact capCheck_sound cap_6_3
  · exact capCheck_sound cap_6_4
  · exact capCheck_sound cap_6_5
  · exact capCheck_sound cap_6_6
  · exact capCheck_sound cap_6_7
  · exact capCheck_sound cap_6_8
  · exact capCheck_sound cap_6_9
  · exact capCheck_sound cap_6_10
  · exact capCheck_sound cap_6_11
  · exact capCheck_sound cap_6_12
  · exact capCheck_sound cap_6_13
  · exact capCheck_sound cap_6_14
  · exact capCheck_sound cap_6_15
  · exact capCheck_sound cap_6_16
  · exact capCheck_sound cap_6_17
  · exact capCheck_sound cap_6_18


theorem cert_30_2 : coreCheck r030 2 = true := by decide +kernel
theorem cert_30_3 : coreCheck r030 3 = true := by decide +kernel
theorem cert_30_4 : coreCheck r030 4 = true := by decide +kernel
theorem cert_30_5 : coreCheck r030 5 = true := by decide +kernel
theorem cert_30_6 : coreCheck r030 6 = true := by decide +kernel
theorem cert_30_7 : coreCheck r030 7 = true := by decide +kernel
theorem cert_30_8 : coreCheck r030 8 = true := by decide +kernel
theorem cert_30_9 : coreCheck r030 9 = true := by decide +kernel
theorem cert_30_10 : coreCheck r030 10 = true := by decide +kernel
theorem cert_30_11 : coreCheck r030 11 = true := by decide +kernel
theorem cert_30_12 : coreCheck r030 12 = true := by decide +kernel
theorem cert_30_13 : coreCheck r030 13 = true := by decide +kernel
theorem cert_30_14 : coreCheck r030 14 = true := by decide +kernel
theorem cert_30_15 : coreCheck r030 15 = true := by decide +kernel
theorem cert_30_16 : coreCheck r030 16 = true := by decide +kernel
theorem cert_30_17 : coreCheck r030 17 = true := by decide +kernel
theorem cert_30_18 : coreCheck r030 18 = true := by decide +kernel
theorem result_30 : CoreResult r030 := by
  refine ⟨caps_6,?_⟩
  intro d hd htop
  change d ≤ 18 at htop
  interval_cases d
  · exact cert_30_2
  · exact cert_30_3
  · exact cert_30_4
  · exact cert_30_5
  · exact cert_30_6
  · exact cert_30_7
  · exact cert_30_8
  · exact cert_30_9
  · exact cert_30_10
  · exact cert_30_11
  · exact cert_30_12
  · exact cert_30_13
  · exact cert_30_14
  · exact cert_30_15
  · exact cert_30_16
  · exact cert_30_17
  · exact cert_30_18


theorem cert_31_2 : coreCheck r031 2 = true := by decide +kernel
theorem cert_31_3 : coreCheck r031 3 = true := by decide +kernel
theorem cert_31_4 : coreCheck r031 4 = true := by decide +kernel
theorem cert_31_5 : coreCheck r031 5 = true := by decide +kernel
theorem cert_31_6 : coreCheck r031 6 = true := by decide +kernel
theorem cert_31_7 : coreCheck r031 7 = true := by decide +kernel
theorem cert_31_8 : coreCheck r031 8 = true := by decide +kernel
theorem cert_31_9 : coreCheck r031 9 = true := by decide +kernel
theorem cert_31_10 : coreCheck r031 10 = true := by decide +kernel
theorem cert_31_11 : coreCheck r031 11 = true := by decide +kernel
theorem cert_31_12 : coreCheck r031 12 = true := by decide +kernel
theorem cert_31_13 : coreCheck r031 13 = true := by decide +kernel
theorem cert_31_14 : coreCheck r031 14 = true := by decide +kernel
theorem cert_31_15 : coreCheck r031 15 = true := by decide +kernel
theorem cert_31_16 : coreCheck r031 16 = true := by decide +kernel
theorem cert_31_17 : coreCheck r031 17 = true := by decide +kernel
theorem cert_31_18 : coreCheck r031 18 = true := by decide +kernel
theorem result_31 : CoreResult r031 := by
  refine ⟨caps_6,?_⟩
  intro d hd htop
  change d ≤ 18 at htop
  interval_cases d
  · exact cert_31_2
  · exact cert_31_3
  · exact cert_31_4
  · exact cert_31_5
  · exact cert_31_6
  · exact cert_31_7
  · exact cert_31_8
  · exact cert_31_9
  · exact cert_31_10
  · exact cert_31_11
  · exact cert_31_12
  · exact cert_31_13
  · exact cert_31_14
  · exact cert_31_15
  · exact cert_31_16
  · exact cert_31_17
  · exact cert_31_18


theorem cert_32_2 : coreCheck r032 2 = true := by decide +kernel
theorem cert_32_3 : coreCheck r032 3 = true := by decide +kernel
theorem cert_32_4 : coreCheck r032 4 = true := by decide +kernel
theorem cert_32_5 : coreCheck r032 5 = true := by decide +kernel
theorem cert_32_6 : coreCheck r032 6 = true := by decide +kernel
theorem cert_32_7 : coreCheck r032 7 = true := by decide +kernel
theorem cert_32_8 : coreCheck r032 8 = true := by decide +kernel
theorem cert_32_9 : coreCheck r032 9 = true := by decide +kernel
theorem cert_32_10 : coreCheck r032 10 = true := by decide +kernel
theorem cert_32_11 : coreCheck r032 11 = true := by decide +kernel
theorem cert_32_12 : coreCheck r032 12 = true := by decide +kernel
theorem cert_32_13 : coreCheck r032 13 = true := by decide +kernel
theorem cert_32_14 : coreCheck r032 14 = true := by decide +kernel
theorem cert_32_15 : coreCheck r032 15 = true := by decide +kernel
theorem cert_32_16 : coreCheck r032 16 = true := by decide +kernel
theorem cert_32_17 : coreCheck r032 17 = true := by decide +kernel
theorem cert_32_18 : coreCheck r032 18 = true := by decide +kernel
theorem result_32 : CoreResult r032 := by
  refine ⟨caps_6,?_⟩
  intro d hd htop
  change d ≤ 18 at htop
  interval_cases d
  · exact cert_32_2
  · exact cert_32_3
  · exact cert_32_4
  · exact cert_32_5
  · exact cert_32_6
  · exact cert_32_7
  · exact cert_32_8
  · exact cert_32_9
  · exact cert_32_10
  · exact cert_32_11
  · exact cert_32_12
  · exact cert_32_13
  · exact cert_32_14
  · exact cert_32_15
  · exact cert_32_16
  · exact cert_32_17
  · exact cert_32_18


theorem cert_33_2 : coreCheck r033 2 = true := by decide +kernel
theorem cert_33_3 : coreCheck r033 3 = true := by decide +kernel
theorem cert_33_4 : coreCheck r033 4 = true := by decide +kernel
theorem cert_33_5 : coreCheck r033 5 = true := by decide +kernel
theorem cert_33_6 : coreCheck r033 6 = true := by decide +kernel
theorem cert_33_7 : coreCheck r033 7 = true := by decide +kernel
theorem cert_33_8 : coreCheck r033 8 = true := by decide +kernel
theorem cert_33_9 : coreCheck r033 9 = true := by decide +kernel
theorem cert_33_10 : coreCheck r033 10 = true := by decide +kernel
theorem cert_33_11 : coreCheck r033 11 = true := by decide +kernel
theorem cert_33_12 : coreCheck r033 12 = true := by decide +kernel
theorem cert_33_13 : coreCheck r033 13 = true := by decide +kernel
theorem cert_33_14 : coreCheck r033 14 = true := by decide +kernel
theorem cert_33_15 : coreCheck r033 15 = true := by decide +kernel
theorem cert_33_16 : coreCheck r033 16 = true := by decide +kernel
theorem cert_33_17 : coreCheck r033 17 = true := by decide +kernel
theorem cert_33_18 : coreCheck r033 18 = true := by decide +kernel
theorem result_33 : CoreResult r033 := by
  refine ⟨caps_6,?_⟩
  intro d hd htop
  change d ≤ 18 at htop
  interval_cases d
  · exact cert_33_2
  · exact cert_33_3
  · exact cert_33_4
  · exact cert_33_5
  · exact cert_33_6
  · exact cert_33_7
  · exact cert_33_8
  · exact cert_33_9
  · exact cert_33_10
  · exact cert_33_11
  · exact cert_33_12
  · exact cert_33_13
  · exact cert_33_14
  · exact cert_33_15
  · exact cert_33_16
  · exact cert_33_17
  · exact cert_33_18


theorem cert_34_2 : coreCheck r034 2 = true := by decide +kernel
theorem cert_34_3 : coreCheck r034 3 = true := by decide +kernel
theorem cert_34_4 : coreCheck r034 4 = true := by decide +kernel
theorem cert_34_5 : coreCheck r034 5 = true := by decide +kernel
theorem cert_34_6 : coreCheck r034 6 = true := by decide +kernel
theorem cert_34_7 : coreCheck r034 7 = true := by decide +kernel
theorem cert_34_8 : coreCheck r034 8 = true := by decide +kernel
theorem cert_34_9 : coreCheck r034 9 = true := by decide +kernel
theorem cert_34_10 : coreCheck r034 10 = true := by decide +kernel
theorem cert_34_11 : coreCheck r034 11 = true := by decide +kernel
theorem cert_34_12 : coreCheck r034 12 = true := by decide +kernel
theorem cert_34_13 : coreCheck r034 13 = true := by decide +kernel
theorem cert_34_14 : coreCheck r034 14 = true := by decide +kernel
theorem cert_34_15 : coreCheck r034 15 = true := by decide +kernel
theorem cert_34_16 : coreCheck r034 16 = true := by decide +kernel
theorem cert_34_17 : coreCheck r034 17 = true := by decide +kernel
theorem cert_34_18 : coreCheck r034 18 = true := by decide +kernel
theorem result_34 : CoreResult r034 := by
  refine ⟨caps_6,?_⟩
  intro d hd htop
  change d ≤ 18 at htop
  interval_cases d
  · exact cert_34_2
  · exact cert_34_3
  · exact cert_34_4
  · exact cert_34_5
  · exact cert_34_6
  · exact cert_34_7
  · exact cert_34_8
  · exact cert_34_9
  · exact cert_34_10
  · exact cert_34_11
  · exact cert_34_12
  · exact cert_34_13
  · exact cert_34_14
  · exact cert_34_15
  · exact cert_34_16
  · exact cert_34_17
  · exact cert_34_18


theorem cert_35_2 : coreCheck r035 2 = true := by decide +kernel
theorem cert_35_3 : coreCheck r035 3 = true := by decide +kernel
theorem cert_35_4 : coreCheck r035 4 = true := by decide +kernel
theorem cert_35_5 : coreCheck r035 5 = true := by decide +kernel
theorem cert_35_6 : coreCheck r035 6 = true := by decide +kernel
theorem cert_35_7 : coreCheck r035 7 = true := by decide +kernel
theorem cert_35_8 : coreCheck r035 8 = true := by decide +kernel
theorem cert_35_9 : coreCheck r035 9 = true := by decide +kernel
theorem cert_35_10 : coreCheck r035 10 = true := by decide +kernel
theorem cert_35_11 : coreCheck r035 11 = true := by decide +kernel
theorem cert_35_12 : coreCheck r035 12 = true := by decide +kernel
theorem cert_35_13 : coreCheck r035 13 = true := by decide +kernel
theorem cert_35_14 : coreCheck r035 14 = true := by decide +kernel
theorem cert_35_15 : coreCheck r035 15 = true := by decide +kernel
theorem cert_35_16 : coreCheck r035 16 = true := by decide +kernel
theorem cert_35_17 : coreCheck r035 17 = true := by decide +kernel
theorem cert_35_18 : coreCheck r035 18 = true := by decide +kernel
theorem result_35 : CoreResult r035 := by
  refine ⟨caps_6,?_⟩
  intro d hd htop
  change d ≤ 18 at htop
  interval_cases d
  · exact cert_35_2
  · exact cert_35_3
  · exact cert_35_4
  · exact cert_35_5
  · exact cert_35_6
  · exact cert_35_7
  · exact cert_35_8
  · exact cert_35_9
  · exact cert_35_10
  · exact cert_35_11
  · exact cert_35_12
  · exact cert_35_13
  · exact cert_35_14
  · exact cert_35_15
  · exact cert_35_16
  · exact cert_35_17
  · exact cert_35_18

theorem results_g6 (i : ℕ) (hi : i < (recordsFor 6).size) : CoreResult (recordAt 6 i) := by
  change i < 6 at hi
  interval_cases i
  · exact result_30
  · exact result_31
  · exact result_32
  · exact result_33
  · exact result_34
  · exact result_35
end MO121687.FiniteGrid
