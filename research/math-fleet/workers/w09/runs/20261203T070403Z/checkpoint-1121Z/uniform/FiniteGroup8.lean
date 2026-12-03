import CoreResult
import Mathlib.Tactic.IntervalCases

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000


private theorem cap_8_2 : capCheck 8 2 6 5 = true := by decide +kernel
private theorem cap_8_3 : capCheck 8 3 6 5 = true := by decide +kernel
private theorem cap_8_4 : capCheck 8 4 6 5 = true := by decide +kernel
private theorem cap_8_5 : capCheck 8 5 6 5 = true := by decide +kernel
private theorem cap_8_6 : capCheck 8 6 6 5 = true := by decide +kernel
private theorem cap_8_7 : capCheck 8 7 6 5 = true := by decide +kernel
private theorem cap_8_8 : capCheck 8 8 6 5 = true := by decide +kernel
private theorem cap_8_9 : capCheck 8 9 6 5 = true := by decide +kernel
private theorem cap_8_10 : capCheck 8 10 6 5 = true := by decide +kernel
private theorem cap_8_11 : capCheck 8 11 6 5 = true := by decide +kernel
private theorem cap_8_12 : capCheck 8 12 6 5 = true := by decide +kernel
private theorem cap_8_13 : capCheck 8 13 6 5 = true := by decide +kernel
private theorem cap_8_14 : capCheck 8 14 6 5 = true := by decide +kernel
private theorem cap_8_15 : capCheck 8 15 6 5 = true := by decide +kernel
private theorem cap_8_16 : capCheck 8 16 6 5 = true := by decide +kernel
private theorem cap_8_17 : capCheck 8 17 6 5 = true := by decide +kernel
private theorem cap_8_18 : capCheck 8 18 6 5 = true := by decide +kernel
private theorem cap_8_19 : capCheck 8 19 6 5 = true := by decide +kernel
private theorem cap_8_20 : capCheck 8 20 6 5 = true := by decide +kernel
private theorem cap_8_21 : capCheck 8 21 6 5 = true := by decide +kernel
private theorem cap_8_22 : capCheck 8 22 6 5 = true := by decide +kernel
private theorem cap_8_23 : capCheck 8 23 6 5 = true := by decide +kernel
private theorem cap_8_24 : capCheck 8 24 6 5 = true := by decide +kernel
theorem caps_8 : CapOK 8 6 5 := by
  intro d hd htop
  change d ≤ 24 at htop
  interval_cases d
  · exact capCheck_sound cap_8_2
  · exact capCheck_sound cap_8_3
  · exact capCheck_sound cap_8_4
  · exact capCheck_sound cap_8_5
  · exact capCheck_sound cap_8_6
  · exact capCheck_sound cap_8_7
  · exact capCheck_sound cap_8_8
  · exact capCheck_sound cap_8_9
  · exact capCheck_sound cap_8_10
  · exact capCheck_sound cap_8_11
  · exact capCheck_sound cap_8_12
  · exact capCheck_sound cap_8_13
  · exact capCheck_sound cap_8_14
  · exact capCheck_sound cap_8_15
  · exact capCheck_sound cap_8_16
  · exact capCheck_sound cap_8_17
  · exact capCheck_sound cap_8_18
  · exact capCheck_sound cap_8_19
  · exact capCheck_sound cap_8_20
  · exact capCheck_sound cap_8_21
  · exact capCheck_sound cap_8_22
  · exact capCheck_sound cap_8_23
  · exact capCheck_sound cap_8_24


theorem cert_42_2 : coreCheck r042 2 = true := by decide +kernel
theorem cert_42_3 : coreCheck r042 3 = true := by decide +kernel
theorem cert_42_4 : coreCheck r042 4 = true := by decide +kernel
theorem cert_42_5 : coreCheck r042 5 = true := by decide +kernel
theorem cert_42_6 : coreCheck r042 6 = true := by decide +kernel
theorem cert_42_7 : coreCheck r042 7 = true := by decide +kernel
theorem cert_42_8 : coreCheck r042 8 = true := by decide +kernel
theorem cert_42_9 : coreCheck r042 9 = true := by decide +kernel
theorem cert_42_10 : coreCheck r042 10 = true := by decide +kernel
theorem cert_42_11 : coreCheck r042 11 = true := by decide +kernel
theorem cert_42_12 : coreCheck r042 12 = true := by decide +kernel
theorem cert_42_13 : coreCheck r042 13 = true := by decide +kernel
theorem cert_42_14 : coreCheck r042 14 = true := by decide +kernel
theorem cert_42_15 : coreCheck r042 15 = true := by decide +kernel
theorem cert_42_16 : coreCheck r042 16 = true := by decide +kernel
theorem cert_42_17 : coreCheck r042 17 = true := by decide +kernel
theorem cert_42_18 : coreCheck r042 18 = true := by decide +kernel
theorem cert_42_19 : coreCheck r042 19 = true := by decide +kernel
theorem cert_42_20 : coreCheck r042 20 = true := by decide +kernel
theorem cert_42_21 : coreCheck r042 21 = true := by decide +kernel
theorem cert_42_22 : coreCheck r042 22 = true := by decide +kernel
theorem cert_42_23 : coreCheck r042 23 = true := by decide +kernel
theorem cert_42_24 : coreCheck r042 24 = true := by decide +kernel
theorem result_42 : CoreResult r042 := by
  refine ⟨caps_8,?_⟩
  intro d hd htop
  change d ≤ 24 at htop
  interval_cases d
  · exact cert_42_2
  · exact cert_42_3
  · exact cert_42_4
  · exact cert_42_5
  · exact cert_42_6
  · exact cert_42_7
  · exact cert_42_8
  · exact cert_42_9
  · exact cert_42_10
  · exact cert_42_11
  · exact cert_42_12
  · exact cert_42_13
  · exact cert_42_14
  · exact cert_42_15
  · exact cert_42_16
  · exact cert_42_17
  · exact cert_42_18
  · exact cert_42_19
  · exact cert_42_20
  · exact cert_42_21
  · exact cert_42_22
  · exact cert_42_23
  · exact cert_42_24


theorem cert_43_2 : coreCheck r043 2 = true := by decide +kernel
theorem cert_43_3 : coreCheck r043 3 = true := by decide +kernel
theorem cert_43_4 : coreCheck r043 4 = true := by decide +kernel
theorem cert_43_5 : coreCheck r043 5 = true := by decide +kernel
theorem cert_43_6 : coreCheck r043 6 = true := by decide +kernel
theorem cert_43_7 : coreCheck r043 7 = true := by decide +kernel
theorem cert_43_8 : coreCheck r043 8 = true := by decide +kernel
theorem cert_43_9 : coreCheck r043 9 = true := by decide +kernel
theorem cert_43_10 : coreCheck r043 10 = true := by decide +kernel
theorem cert_43_11 : coreCheck r043 11 = true := by decide +kernel
theorem cert_43_12 : coreCheck r043 12 = true := by decide +kernel
theorem cert_43_13 : coreCheck r043 13 = true := by decide +kernel
theorem cert_43_14 : coreCheck r043 14 = true := by decide +kernel
theorem cert_43_15 : coreCheck r043 15 = true := by decide +kernel
theorem cert_43_16 : coreCheck r043 16 = true := by decide +kernel
theorem cert_43_17 : coreCheck r043 17 = true := by decide +kernel
theorem cert_43_18 : coreCheck r043 18 = true := by decide +kernel
theorem cert_43_19 : coreCheck r043 19 = true := by decide +kernel
theorem cert_43_20 : coreCheck r043 20 = true := by decide +kernel
theorem cert_43_21 : coreCheck r043 21 = true := by decide +kernel
theorem cert_43_22 : coreCheck r043 22 = true := by decide +kernel
theorem cert_43_23 : coreCheck r043 23 = true := by decide +kernel
theorem cert_43_24 : coreCheck r043 24 = true := by decide +kernel
theorem result_43 : CoreResult r043 := by
  refine ⟨caps_8,?_⟩
  intro d hd htop
  change d ≤ 24 at htop
  interval_cases d
  · exact cert_43_2
  · exact cert_43_3
  · exact cert_43_4
  · exact cert_43_5
  · exact cert_43_6
  · exact cert_43_7
  · exact cert_43_8
  · exact cert_43_9
  · exact cert_43_10
  · exact cert_43_11
  · exact cert_43_12
  · exact cert_43_13
  · exact cert_43_14
  · exact cert_43_15
  · exact cert_43_16
  · exact cert_43_17
  · exact cert_43_18
  · exact cert_43_19
  · exact cert_43_20
  · exact cert_43_21
  · exact cert_43_22
  · exact cert_43_23
  · exact cert_43_24


theorem cert_44_2 : coreCheck r044 2 = true := by decide +kernel
theorem cert_44_3 : coreCheck r044 3 = true := by decide +kernel
theorem cert_44_4 : coreCheck r044 4 = true := by decide +kernel
theorem cert_44_5 : coreCheck r044 5 = true := by decide +kernel
theorem cert_44_6 : coreCheck r044 6 = true := by decide +kernel
theorem cert_44_7 : coreCheck r044 7 = true := by decide +kernel
theorem cert_44_8 : coreCheck r044 8 = true := by decide +kernel
theorem cert_44_9 : coreCheck r044 9 = true := by decide +kernel
theorem cert_44_10 : coreCheck r044 10 = true := by decide +kernel
theorem cert_44_11 : coreCheck r044 11 = true := by decide +kernel
theorem cert_44_12 : coreCheck r044 12 = true := by decide +kernel
theorem cert_44_13 : coreCheck r044 13 = true := by decide +kernel
theorem cert_44_14 : coreCheck r044 14 = true := by decide +kernel
theorem cert_44_15 : coreCheck r044 15 = true := by decide +kernel
theorem cert_44_16 : coreCheck r044 16 = true := by decide +kernel
theorem cert_44_17 : coreCheck r044 17 = true := by decide +kernel
theorem cert_44_18 : coreCheck r044 18 = true := by decide +kernel
theorem cert_44_19 : coreCheck r044 19 = true := by decide +kernel
theorem cert_44_20 : coreCheck r044 20 = true := by decide +kernel
theorem cert_44_21 : coreCheck r044 21 = true := by decide +kernel
theorem cert_44_22 : coreCheck r044 22 = true := by decide +kernel
theorem cert_44_23 : coreCheck r044 23 = true := by decide +kernel
theorem cert_44_24 : coreCheck r044 24 = true := by decide +kernel
theorem result_44 : CoreResult r044 := by
  refine ⟨caps_8,?_⟩
  intro d hd htop
  change d ≤ 24 at htop
  interval_cases d
  · exact cert_44_2
  · exact cert_44_3
  · exact cert_44_4
  · exact cert_44_5
  · exact cert_44_6
  · exact cert_44_7
  · exact cert_44_8
  · exact cert_44_9
  · exact cert_44_10
  · exact cert_44_11
  · exact cert_44_12
  · exact cert_44_13
  · exact cert_44_14
  · exact cert_44_15
  · exact cert_44_16
  · exact cert_44_17
  · exact cert_44_18
  · exact cert_44_19
  · exact cert_44_20
  · exact cert_44_21
  · exact cert_44_22
  · exact cert_44_23
  · exact cert_44_24


theorem cert_45_2 : coreCheck r045 2 = true := by decide +kernel
theorem cert_45_3 : coreCheck r045 3 = true := by decide +kernel
theorem cert_45_4 : coreCheck r045 4 = true := by decide +kernel
theorem cert_45_5 : coreCheck r045 5 = true := by decide +kernel
theorem cert_45_6 : coreCheck r045 6 = true := by decide +kernel
theorem cert_45_7 : coreCheck r045 7 = true := by decide +kernel
theorem cert_45_8 : coreCheck r045 8 = true := by decide +kernel
theorem cert_45_9 : coreCheck r045 9 = true := by decide +kernel
theorem cert_45_10 : coreCheck r045 10 = true := by decide +kernel
theorem cert_45_11 : coreCheck r045 11 = true := by decide +kernel
theorem cert_45_12 : coreCheck r045 12 = true := by decide +kernel
theorem cert_45_13 : coreCheck r045 13 = true := by decide +kernel
theorem cert_45_14 : coreCheck r045 14 = true := by decide +kernel
theorem cert_45_15 : coreCheck r045 15 = true := by decide +kernel
theorem cert_45_16 : coreCheck r045 16 = true := by decide +kernel
theorem cert_45_17 : coreCheck r045 17 = true := by decide +kernel
theorem cert_45_18 : coreCheck r045 18 = true := by decide +kernel
theorem cert_45_19 : coreCheck r045 19 = true := by decide +kernel
theorem cert_45_20 : coreCheck r045 20 = true := by decide +kernel
theorem cert_45_21 : coreCheck r045 21 = true := by decide +kernel
theorem cert_45_22 : coreCheck r045 22 = true := by decide +kernel
theorem cert_45_23 : coreCheck r045 23 = true := by decide +kernel
theorem cert_45_24 : coreCheck r045 24 = true := by decide +kernel
theorem result_45 : CoreResult r045 := by
  refine ⟨caps_8,?_⟩
  intro d hd htop
  change d ≤ 24 at htop
  interval_cases d
  · exact cert_45_2
  · exact cert_45_3
  · exact cert_45_4
  · exact cert_45_5
  · exact cert_45_6
  · exact cert_45_7
  · exact cert_45_8
  · exact cert_45_9
  · exact cert_45_10
  · exact cert_45_11
  · exact cert_45_12
  · exact cert_45_13
  · exact cert_45_14
  · exact cert_45_15
  · exact cert_45_16
  · exact cert_45_17
  · exact cert_45_18
  · exact cert_45_19
  · exact cert_45_20
  · exact cert_45_21
  · exact cert_45_22
  · exact cert_45_23
  · exact cert_45_24


theorem cert_46_2 : coreCheck r046 2 = true := by decide +kernel
theorem cert_46_3 : coreCheck r046 3 = true := by decide +kernel
theorem cert_46_4 : coreCheck r046 4 = true := by decide +kernel
theorem cert_46_5 : coreCheck r046 5 = true := by decide +kernel
theorem cert_46_6 : coreCheck r046 6 = true := by decide +kernel
theorem cert_46_7 : coreCheck r046 7 = true := by decide +kernel
theorem cert_46_8 : coreCheck r046 8 = true := by decide +kernel
theorem cert_46_9 : coreCheck r046 9 = true := by decide +kernel
theorem cert_46_10 : coreCheck r046 10 = true := by decide +kernel
theorem cert_46_11 : coreCheck r046 11 = true := by decide +kernel
theorem cert_46_12 : coreCheck r046 12 = true := by decide +kernel
theorem cert_46_13 : coreCheck r046 13 = true := by decide +kernel
theorem cert_46_14 : coreCheck r046 14 = true := by decide +kernel
theorem cert_46_15 : coreCheck r046 15 = true := by decide +kernel
theorem cert_46_16 : coreCheck r046 16 = true := by decide +kernel
theorem cert_46_17 : coreCheck r046 17 = true := by decide +kernel
theorem cert_46_18 : coreCheck r046 18 = true := by decide +kernel
theorem cert_46_19 : coreCheck r046 19 = true := by decide +kernel
theorem cert_46_20 : coreCheck r046 20 = true := by decide +kernel
theorem cert_46_21 : coreCheck r046 21 = true := by decide +kernel
theorem cert_46_22 : coreCheck r046 22 = true := by decide +kernel
theorem cert_46_23 : coreCheck r046 23 = true := by decide +kernel
theorem cert_46_24 : coreCheck r046 24 = true := by decide +kernel
theorem result_46 : CoreResult r046 := by
  refine ⟨caps_8,?_⟩
  intro d hd htop
  change d ≤ 24 at htop
  interval_cases d
  · exact cert_46_2
  · exact cert_46_3
  · exact cert_46_4
  · exact cert_46_5
  · exact cert_46_6
  · exact cert_46_7
  · exact cert_46_8
  · exact cert_46_9
  · exact cert_46_10
  · exact cert_46_11
  · exact cert_46_12
  · exact cert_46_13
  · exact cert_46_14
  · exact cert_46_15
  · exact cert_46_16
  · exact cert_46_17
  · exact cert_46_18
  · exact cert_46_19
  · exact cert_46_20
  · exact cert_46_21
  · exact cert_46_22
  · exact cert_46_23
  · exact cert_46_24


theorem cert_47_2 : coreCheck r047 2 = true := by decide +kernel
theorem cert_47_3 : coreCheck r047 3 = true := by decide +kernel
theorem cert_47_4 : coreCheck r047 4 = true := by decide +kernel
theorem cert_47_5 : coreCheck r047 5 = true := by decide +kernel
theorem cert_47_6 : coreCheck r047 6 = true := by decide +kernel
theorem cert_47_7 : coreCheck r047 7 = true := by decide +kernel
theorem cert_47_8 : coreCheck r047 8 = true := by decide +kernel
theorem cert_47_9 : coreCheck r047 9 = true := by decide +kernel
theorem cert_47_10 : coreCheck r047 10 = true := by decide +kernel
theorem cert_47_11 : coreCheck r047 11 = true := by decide +kernel
theorem cert_47_12 : coreCheck r047 12 = true := by decide +kernel
theorem cert_47_13 : coreCheck r047 13 = true := by decide +kernel
theorem cert_47_14 : coreCheck r047 14 = true := by decide +kernel
theorem cert_47_15 : coreCheck r047 15 = true := by decide +kernel
theorem cert_47_16 : coreCheck r047 16 = true := by decide +kernel
theorem cert_47_17 : coreCheck r047 17 = true := by decide +kernel
theorem cert_47_18 : coreCheck r047 18 = true := by decide +kernel
theorem cert_47_19 : coreCheck r047 19 = true := by decide +kernel
theorem cert_47_20 : coreCheck r047 20 = true := by decide +kernel
theorem cert_47_21 : coreCheck r047 21 = true := by decide +kernel
theorem cert_47_22 : coreCheck r047 22 = true := by decide +kernel
theorem cert_47_23 : coreCheck r047 23 = true := by decide +kernel
theorem cert_47_24 : coreCheck r047 24 = true := by decide +kernel
theorem result_47 : CoreResult r047 := by
  refine ⟨caps_8,?_⟩
  intro d hd htop
  change d ≤ 24 at htop
  interval_cases d
  · exact cert_47_2
  · exact cert_47_3
  · exact cert_47_4
  · exact cert_47_5
  · exact cert_47_6
  · exact cert_47_7
  · exact cert_47_8
  · exact cert_47_9
  · exact cert_47_10
  · exact cert_47_11
  · exact cert_47_12
  · exact cert_47_13
  · exact cert_47_14
  · exact cert_47_15
  · exact cert_47_16
  · exact cert_47_17
  · exact cert_47_18
  · exact cert_47_19
  · exact cert_47_20
  · exact cert_47_21
  · exact cert_47_22
  · exact cert_47_23
  · exact cert_47_24

theorem results_g8 (i : ℕ) (hi : i < (recordsFor 8).size) : CoreResult (recordAt 8 i) := by
  change i < 6 at hi
  interval_cases i
  · exact result_42
  · exact result_43
  · exact result_44
  · exact result_45
  · exact result_46
  · exact result_47
end MO121687.FiniteGrid
