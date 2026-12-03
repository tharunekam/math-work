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


theorem cert_55_2 : coreCheck r055 2 = true := by decide +kernel
theorem cert_55_3 : coreCheck r055 3 = true := by decide +kernel
theorem cert_55_4 : coreCheck r055 4 = true := by decide +kernel
theorem cert_55_5 : coreCheck r055 5 = true := by decide +kernel
theorem cert_55_6 : coreCheck r055 6 = true := by decide +kernel
theorem cert_55_7 : coreCheck r055 7 = true := by decide +kernel
theorem cert_55_8 : coreCheck r055 8 = true := by decide +kernel
theorem cert_55_9 : coreCheck r055 9 = true := by decide +kernel
theorem cert_55_10 : coreCheck r055 10 = true := by decide +kernel
theorem cert_55_11 : coreCheck r055 11 = true := by decide +kernel
theorem cert_55_12 : coreCheck r055 12 = true := by decide +kernel
theorem cert_55_13 : coreCheck r055 13 = true := by decide +kernel
theorem cert_55_14 : coreCheck r055 14 = true := by decide +kernel
theorem cert_55_15 : coreCheck r055 15 = true := by decide +kernel
theorem cert_55_16 : coreCheck r055 16 = true := by decide +kernel
theorem cert_55_17 : coreCheck r055 17 = true := by decide +kernel
theorem cert_55_18 : coreCheck r055 18 = true := by decide +kernel
theorem cert_55_19 : coreCheck r055 19 = true := by decide +kernel
theorem cert_55_20 : coreCheck r055 20 = true := by decide +kernel
theorem cert_55_21 : coreCheck r055 21 = true := by decide +kernel
theorem cert_55_22 : coreCheck r055 22 = true := by decide +kernel
theorem cert_55_23 : coreCheck r055 23 = true := by decide +kernel
theorem cert_55_24 : coreCheck r055 24 = true := by decide +kernel
theorem cert_55_25 : coreCheck r055 25 = true := by decide +kernel
theorem cert_55_26 : coreCheck r055 26 = true := by decide +kernel
theorem cert_55_27 : coreCheck r055 27 = true := by decide +kernel
theorem cert_55_28 : coreCheck r055 28 = true := by decide +kernel
theorem cert_55_29 : coreCheck r055 29 = true := by decide +kernel
theorem cert_55_30 : coreCheck r055 30 = true := by decide +kernel
theorem result_55 : CoreResult r055 := by
  refine ⟨caps_10,?_⟩
  intro d hd htop
  change d ≤ 30 at htop
  interval_cases d
  · exact cert_55_2
  · exact cert_55_3
  · exact cert_55_4
  · exact cert_55_5
  · exact cert_55_6
  · exact cert_55_7
  · exact cert_55_8
  · exact cert_55_9
  · exact cert_55_10
  · exact cert_55_11
  · exact cert_55_12
  · exact cert_55_13
  · exact cert_55_14
  · exact cert_55_15
  · exact cert_55_16
  · exact cert_55_17
  · exact cert_55_18
  · exact cert_55_19
  · exact cert_55_20
  · exact cert_55_21
  · exact cert_55_22
  · exact cert_55_23
  · exact cert_55_24
  · exact cert_55_25
  · exact cert_55_26
  · exact cert_55_27
  · exact cert_55_28
  · exact cert_55_29
  · exact cert_55_30


theorem cert_56_2 : coreCheck r056 2 = true := by decide +kernel
theorem cert_56_3 : coreCheck r056 3 = true := by decide +kernel
theorem cert_56_4 : coreCheck r056 4 = true := by decide +kernel
theorem cert_56_5 : coreCheck r056 5 = true := by decide +kernel
theorem cert_56_6 : coreCheck r056 6 = true := by decide +kernel
theorem cert_56_7 : coreCheck r056 7 = true := by decide +kernel
theorem cert_56_8 : coreCheck r056 8 = true := by decide +kernel
theorem cert_56_9 : coreCheck r056 9 = true := by decide +kernel
theorem cert_56_10 : coreCheck r056 10 = true := by decide +kernel
theorem cert_56_11 : coreCheck r056 11 = true := by decide +kernel
theorem cert_56_12 : coreCheck r056 12 = true := by decide +kernel
theorem cert_56_13 : coreCheck r056 13 = true := by decide +kernel
theorem cert_56_14 : coreCheck r056 14 = true := by decide +kernel
theorem cert_56_15 : coreCheck r056 15 = true := by decide +kernel
theorem cert_56_16 : coreCheck r056 16 = true := by decide +kernel
theorem cert_56_17 : coreCheck r056 17 = true := by decide +kernel
theorem cert_56_18 : coreCheck r056 18 = true := by decide +kernel
theorem cert_56_19 : coreCheck r056 19 = true := by decide +kernel
theorem cert_56_20 : coreCheck r056 20 = true := by decide +kernel
theorem cert_56_21 : coreCheck r056 21 = true := by decide +kernel
theorem cert_56_22 : coreCheck r056 22 = true := by decide +kernel
theorem cert_56_23 : coreCheck r056 23 = true := by decide +kernel
theorem cert_56_24 : coreCheck r056 24 = true := by decide +kernel
theorem cert_56_25 : coreCheck r056 25 = true := by decide +kernel
theorem cert_56_26 : coreCheck r056 26 = true := by decide +kernel
theorem cert_56_27 : coreCheck r056 27 = true := by decide +kernel
theorem cert_56_28 : coreCheck r056 28 = true := by decide +kernel
theorem cert_56_29 : coreCheck r056 29 = true := by decide +kernel
theorem cert_56_30 : coreCheck r056 30 = true := by decide +kernel
theorem result_56 : CoreResult r056 := by
  refine ⟨caps_10,?_⟩
  intro d hd htop
  change d ≤ 30 at htop
  interval_cases d
  · exact cert_56_2
  · exact cert_56_3
  · exact cert_56_4
  · exact cert_56_5
  · exact cert_56_6
  · exact cert_56_7
  · exact cert_56_8
  · exact cert_56_9
  · exact cert_56_10
  · exact cert_56_11
  · exact cert_56_12
  · exact cert_56_13
  · exact cert_56_14
  · exact cert_56_15
  · exact cert_56_16
  · exact cert_56_17
  · exact cert_56_18
  · exact cert_56_19
  · exact cert_56_20
  · exact cert_56_21
  · exact cert_56_22
  · exact cert_56_23
  · exact cert_56_24
  · exact cert_56_25
  · exact cert_56_26
  · exact cert_56_27
  · exact cert_56_28
  · exact cert_56_29
  · exact cert_56_30


theorem cert_57_2 : coreCheck r057 2 = true := by decide +kernel
theorem cert_57_3 : coreCheck r057 3 = true := by decide +kernel
theorem cert_57_4 : coreCheck r057 4 = true := by decide +kernel
theorem cert_57_5 : coreCheck r057 5 = true := by decide +kernel
theorem cert_57_6 : coreCheck r057 6 = true := by decide +kernel
theorem cert_57_7 : coreCheck r057 7 = true := by decide +kernel
theorem cert_57_8 : coreCheck r057 8 = true := by decide +kernel
theorem cert_57_9 : coreCheck r057 9 = true := by decide +kernel
theorem cert_57_10 : coreCheck r057 10 = true := by decide +kernel
theorem cert_57_11 : coreCheck r057 11 = true := by decide +kernel
theorem cert_57_12 : coreCheck r057 12 = true := by decide +kernel
theorem cert_57_13 : coreCheck r057 13 = true := by decide +kernel
theorem cert_57_14 : coreCheck r057 14 = true := by decide +kernel
theorem cert_57_15 : coreCheck r057 15 = true := by decide +kernel
theorem cert_57_16 : coreCheck r057 16 = true := by decide +kernel
theorem cert_57_17 : coreCheck r057 17 = true := by decide +kernel
theorem cert_57_18 : coreCheck r057 18 = true := by decide +kernel
theorem cert_57_19 : coreCheck r057 19 = true := by decide +kernel
theorem cert_57_20 : coreCheck r057 20 = true := by decide +kernel
theorem cert_57_21 : coreCheck r057 21 = true := by decide +kernel
theorem cert_57_22 : coreCheck r057 22 = true := by decide +kernel
theorem cert_57_23 : coreCheck r057 23 = true := by decide +kernel
theorem cert_57_24 : coreCheck r057 24 = true := by decide +kernel
theorem cert_57_25 : coreCheck r057 25 = true := by decide +kernel
theorem cert_57_26 : coreCheck r057 26 = true := by decide +kernel
theorem cert_57_27 : coreCheck r057 27 = true := by decide +kernel
theorem cert_57_28 : coreCheck r057 28 = true := by decide +kernel
theorem cert_57_29 : coreCheck r057 29 = true := by decide +kernel
theorem cert_57_30 : coreCheck r057 30 = true := by decide +kernel
theorem result_57 : CoreResult r057 := by
  refine ⟨caps_10,?_⟩
  intro d hd htop
  change d ≤ 30 at htop
  interval_cases d
  · exact cert_57_2
  · exact cert_57_3
  · exact cert_57_4
  · exact cert_57_5
  · exact cert_57_6
  · exact cert_57_7
  · exact cert_57_8
  · exact cert_57_9
  · exact cert_57_10
  · exact cert_57_11
  · exact cert_57_12
  · exact cert_57_13
  · exact cert_57_14
  · exact cert_57_15
  · exact cert_57_16
  · exact cert_57_17
  · exact cert_57_18
  · exact cert_57_19
  · exact cert_57_20
  · exact cert_57_21
  · exact cert_57_22
  · exact cert_57_23
  · exact cert_57_24
  · exact cert_57_25
  · exact cert_57_26
  · exact cert_57_27
  · exact cert_57_28
  · exact cert_57_29
  · exact cert_57_30


theorem cert_58_2 : coreCheck r058 2 = true := by decide +kernel
theorem cert_58_3 : coreCheck r058 3 = true := by decide +kernel
theorem cert_58_4 : coreCheck r058 4 = true := by decide +kernel
theorem cert_58_5 : coreCheck r058 5 = true := by decide +kernel
theorem cert_58_6 : coreCheck r058 6 = true := by decide +kernel
theorem cert_58_7 : coreCheck r058 7 = true := by decide +kernel
theorem cert_58_8 : coreCheck r058 8 = true := by decide +kernel
theorem cert_58_9 : coreCheck r058 9 = true := by decide +kernel
theorem cert_58_10 : coreCheck r058 10 = true := by decide +kernel
theorem cert_58_11 : coreCheck r058 11 = true := by decide +kernel
theorem cert_58_12 : coreCheck r058 12 = true := by decide +kernel
theorem cert_58_13 : coreCheck r058 13 = true := by decide +kernel
theorem cert_58_14 : coreCheck r058 14 = true := by decide +kernel
theorem cert_58_15 : coreCheck r058 15 = true := by decide +kernel
theorem cert_58_16 : coreCheck r058 16 = true := by decide +kernel
theorem cert_58_17 : coreCheck r058 17 = true := by decide +kernel
theorem cert_58_18 : coreCheck r058 18 = true := by decide +kernel
theorem cert_58_19 : coreCheck r058 19 = true := by decide +kernel
theorem cert_58_20 : coreCheck r058 20 = true := by decide +kernel
theorem cert_58_21 : coreCheck r058 21 = true := by decide +kernel
theorem cert_58_22 : coreCheck r058 22 = true := by decide +kernel
theorem cert_58_23 : coreCheck r058 23 = true := by decide +kernel
theorem cert_58_24 : coreCheck r058 24 = true := by decide +kernel
theorem cert_58_25 : coreCheck r058 25 = true := by decide +kernel
theorem cert_58_26 : coreCheck r058 26 = true := by decide +kernel
theorem cert_58_27 : coreCheck r058 27 = true := by decide +kernel
theorem cert_58_28 : coreCheck r058 28 = true := by decide +kernel
theorem cert_58_29 : coreCheck r058 29 = true := by decide +kernel
theorem cert_58_30 : coreCheck r058 30 = true := by decide +kernel
theorem result_58 : CoreResult r058 := by
  refine ⟨caps_10,?_⟩
  intro d hd htop
  change d ≤ 30 at htop
  interval_cases d
  · exact cert_58_2
  · exact cert_58_3
  · exact cert_58_4
  · exact cert_58_5
  · exact cert_58_6
  · exact cert_58_7
  · exact cert_58_8
  · exact cert_58_9
  · exact cert_58_10
  · exact cert_58_11
  · exact cert_58_12
  · exact cert_58_13
  · exact cert_58_14
  · exact cert_58_15
  · exact cert_58_16
  · exact cert_58_17
  · exact cert_58_18
  · exact cert_58_19
  · exact cert_58_20
  · exact cert_58_21
  · exact cert_58_22
  · exact cert_58_23
  · exact cert_58_24
  · exact cert_58_25
  · exact cert_58_26
  · exact cert_58_27
  · exact cert_58_28
  · exact cert_58_29
  · exact cert_58_30


theorem cert_59_2 : coreCheck r059 2 = true := by decide +kernel
theorem cert_59_3 : coreCheck r059 3 = true := by decide +kernel
theorem cert_59_4 : coreCheck r059 4 = true := by decide +kernel
theorem cert_59_5 : coreCheck r059 5 = true := by decide +kernel
theorem cert_59_6 : coreCheck r059 6 = true := by decide +kernel
theorem cert_59_7 : coreCheck r059 7 = true := by decide +kernel
theorem cert_59_8 : coreCheck r059 8 = true := by decide +kernel
theorem cert_59_9 : coreCheck r059 9 = true := by decide +kernel
theorem cert_59_10 : coreCheck r059 10 = true := by decide +kernel
theorem cert_59_11 : coreCheck r059 11 = true := by decide +kernel
theorem cert_59_12 : coreCheck r059 12 = true := by decide +kernel
theorem cert_59_13 : coreCheck r059 13 = true := by decide +kernel
theorem cert_59_14 : coreCheck r059 14 = true := by decide +kernel
theorem cert_59_15 : coreCheck r059 15 = true := by decide +kernel
theorem cert_59_16 : coreCheck r059 16 = true := by decide +kernel
theorem cert_59_17 : coreCheck r059 17 = true := by decide +kernel
theorem cert_59_18 : coreCheck r059 18 = true := by decide +kernel
theorem cert_59_19 : coreCheck r059 19 = true := by decide +kernel
theorem cert_59_20 : coreCheck r059 20 = true := by decide +kernel
theorem cert_59_21 : coreCheck r059 21 = true := by decide +kernel
theorem cert_59_22 : coreCheck r059 22 = true := by decide +kernel
theorem cert_59_23 : coreCheck r059 23 = true := by decide +kernel
theorem cert_59_24 : coreCheck r059 24 = true := by decide +kernel
theorem cert_59_25 : coreCheck r059 25 = true := by decide +kernel
theorem cert_59_26 : coreCheck r059 26 = true := by decide +kernel
theorem cert_59_27 : coreCheck r059 27 = true := by decide +kernel
theorem cert_59_28 : coreCheck r059 28 = true := by decide +kernel
theorem cert_59_29 : coreCheck r059 29 = true := by decide +kernel
theorem cert_59_30 : coreCheck r059 30 = true := by decide +kernel
theorem result_59 : CoreResult r059 := by
  refine ⟨caps_10,?_⟩
  intro d hd htop
  change d ≤ 30 at htop
  interval_cases d
  · exact cert_59_2
  · exact cert_59_3
  · exact cert_59_4
  · exact cert_59_5
  · exact cert_59_6
  · exact cert_59_7
  · exact cert_59_8
  · exact cert_59_9
  · exact cert_59_10
  · exact cert_59_11
  · exact cert_59_12
  · exact cert_59_13
  · exact cert_59_14
  · exact cert_59_15
  · exact cert_59_16
  · exact cert_59_17
  · exact cert_59_18
  · exact cert_59_19
  · exact cert_59_20
  · exact cert_59_21
  · exact cert_59_22
  · exact cert_59_23
  · exact cert_59_24
  · exact cert_59_25
  · exact cert_59_26
  · exact cert_59_27
  · exact cert_59_28
  · exact cert_59_29
  · exact cert_59_30


theorem cert_60_2 : coreCheck r060 2 = true := by decide +kernel
theorem cert_60_3 : coreCheck r060 3 = true := by decide +kernel
theorem cert_60_4 : coreCheck r060 4 = true := by decide +kernel
theorem cert_60_5 : coreCheck r060 5 = true := by decide +kernel
theorem cert_60_6 : coreCheck r060 6 = true := by decide +kernel
theorem cert_60_7 : coreCheck r060 7 = true := by decide +kernel
theorem cert_60_8 : coreCheck r060 8 = true := by decide +kernel
theorem cert_60_9 : coreCheck r060 9 = true := by decide +kernel
theorem cert_60_10 : coreCheck r060 10 = true := by decide +kernel
theorem cert_60_11 : coreCheck r060 11 = true := by decide +kernel
theorem cert_60_12 : coreCheck r060 12 = true := by decide +kernel
theorem cert_60_13 : coreCheck r060 13 = true := by decide +kernel
theorem cert_60_14 : coreCheck r060 14 = true := by decide +kernel
theorem cert_60_15 : coreCheck r060 15 = true := by decide +kernel
theorem cert_60_16 : coreCheck r060 16 = true := by decide +kernel
theorem cert_60_17 : coreCheck r060 17 = true := by decide +kernel
theorem cert_60_18 : coreCheck r060 18 = true := by decide +kernel
theorem cert_60_19 : coreCheck r060 19 = true := by decide +kernel
theorem cert_60_20 : coreCheck r060 20 = true := by decide +kernel
theorem cert_60_21 : coreCheck r060 21 = true := by decide +kernel
theorem cert_60_22 : coreCheck r060 22 = true := by decide +kernel
theorem cert_60_23 : coreCheck r060 23 = true := by decide +kernel
theorem cert_60_24 : coreCheck r060 24 = true := by decide +kernel
theorem cert_60_25 : coreCheck r060 25 = true := by decide +kernel
theorem cert_60_26 : coreCheck r060 26 = true := by decide +kernel
theorem cert_60_27 : coreCheck r060 27 = true := by decide +kernel
theorem cert_60_28 : coreCheck r060 28 = true := by decide +kernel
theorem cert_60_29 : coreCheck r060 29 = true := by decide +kernel
theorem cert_60_30 : coreCheck r060 30 = true := by decide +kernel
theorem result_60 : CoreResult r060 := by
  refine ⟨caps_10,?_⟩
  intro d hd htop
  change d ≤ 30 at htop
  interval_cases d
  · exact cert_60_2
  · exact cert_60_3
  · exact cert_60_4
  · exact cert_60_5
  · exact cert_60_6
  · exact cert_60_7
  · exact cert_60_8
  · exact cert_60_9
  · exact cert_60_10
  · exact cert_60_11
  · exact cert_60_12
  · exact cert_60_13
  · exact cert_60_14
  · exact cert_60_15
  · exact cert_60_16
  · exact cert_60_17
  · exact cert_60_18
  · exact cert_60_19
  · exact cert_60_20
  · exact cert_60_21
  · exact cert_60_22
  · exact cert_60_23
  · exact cert_60_24
  · exact cert_60_25
  · exact cert_60_26
  · exact cert_60_27
  · exact cert_60_28
  · exact cert_60_29
  · exact cert_60_30


theorem cert_61_2 : coreCheck r061 2 = true := by decide +kernel
theorem cert_61_3 : coreCheck r061 3 = true := by decide +kernel
theorem cert_61_4 : coreCheck r061 4 = true := by decide +kernel
theorem cert_61_5 : coreCheck r061 5 = true := by decide +kernel
theorem cert_61_6 : coreCheck r061 6 = true := by decide +kernel
theorem cert_61_7 : coreCheck r061 7 = true := by decide +kernel
theorem cert_61_8 : coreCheck r061 8 = true := by decide +kernel
theorem cert_61_9 : coreCheck r061 9 = true := by decide +kernel
theorem cert_61_10 : coreCheck r061 10 = true := by decide +kernel
theorem cert_61_11 : coreCheck r061 11 = true := by decide +kernel
theorem cert_61_12 : coreCheck r061 12 = true := by decide +kernel
theorem cert_61_13 : coreCheck r061 13 = true := by decide +kernel
theorem cert_61_14 : coreCheck r061 14 = true := by decide +kernel
theorem cert_61_15 : coreCheck r061 15 = true := by decide +kernel
theorem cert_61_16 : coreCheck r061 16 = true := by decide +kernel
theorem cert_61_17 : coreCheck r061 17 = true := by decide +kernel
theorem cert_61_18 : coreCheck r061 18 = true := by decide +kernel
theorem cert_61_19 : coreCheck r061 19 = true := by decide +kernel
theorem cert_61_20 : coreCheck r061 20 = true := by decide +kernel
theorem cert_61_21 : coreCheck r061 21 = true := by decide +kernel
theorem cert_61_22 : coreCheck r061 22 = true := by decide +kernel
theorem cert_61_23 : coreCheck r061 23 = true := by decide +kernel
theorem cert_61_24 : coreCheck r061 24 = true := by decide +kernel
theorem cert_61_25 : coreCheck r061 25 = true := by decide +kernel
theorem cert_61_26 : coreCheck r061 26 = true := by decide +kernel
theorem cert_61_27 : coreCheck r061 27 = true := by decide +kernel
theorem cert_61_28 : coreCheck r061 28 = true := by decide +kernel
theorem cert_61_29 : coreCheck r061 29 = true := by decide +kernel
theorem cert_61_30 : coreCheck r061 30 = true := by decide +kernel
theorem result_61 : CoreResult r061 := by
  refine ⟨caps_10,?_⟩
  intro d hd htop
  change d ≤ 30 at htop
  interval_cases d
  · exact cert_61_2
  · exact cert_61_3
  · exact cert_61_4
  · exact cert_61_5
  · exact cert_61_6
  · exact cert_61_7
  · exact cert_61_8
  · exact cert_61_9
  · exact cert_61_10
  · exact cert_61_11
  · exact cert_61_12
  · exact cert_61_13
  · exact cert_61_14
  · exact cert_61_15
  · exact cert_61_16
  · exact cert_61_17
  · exact cert_61_18
  · exact cert_61_19
  · exact cert_61_20
  · exact cert_61_21
  · exact cert_61_22
  · exact cert_61_23
  · exact cert_61_24
  · exact cert_61_25
  · exact cert_61_26
  · exact cert_61_27
  · exact cert_61_28
  · exact cert_61_29
  · exact cert_61_30

theorem results_g10 (i : ℕ) (hi : i < (recordsFor 10).size) : CoreResult (recordAt 10 i) := by
  change i < 7 at hi
  interval_cases i
  · exact result_55
  · exact result_56
  · exact result_57
  · exact result_58
  · exact result_59
  · exact result_60
  · exact result_61
end MO121687.FiniteGrid
