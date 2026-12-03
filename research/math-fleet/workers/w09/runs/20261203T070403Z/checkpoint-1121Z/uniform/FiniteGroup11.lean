import CoreResult
import Mathlib.Tactic.IntervalCases

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000


private theorem cap_11_2 : capCheck 11 2 9 7 = true := by decide +kernel
private theorem cap_11_3 : capCheck 11 3 9 7 = true := by decide +kernel
private theorem cap_11_4 : capCheck 11 4 9 7 = true := by decide +kernel
private theorem cap_11_5 : capCheck 11 5 9 7 = true := by decide +kernel
private theorem cap_11_6 : capCheck 11 6 9 7 = true := by decide +kernel
private theorem cap_11_7 : capCheck 11 7 9 7 = true := by decide +kernel
private theorem cap_11_8 : capCheck 11 8 9 7 = true := by decide +kernel
private theorem cap_11_9 : capCheck 11 9 9 7 = true := by decide +kernel
private theorem cap_11_10 : capCheck 11 10 9 7 = true := by decide +kernel
private theorem cap_11_11 : capCheck 11 11 9 7 = true := by decide +kernel
private theorem cap_11_12 : capCheck 11 12 9 7 = true := by decide +kernel
private theorem cap_11_13 : capCheck 11 13 9 7 = true := by decide +kernel
private theorem cap_11_14 : capCheck 11 14 9 7 = true := by decide +kernel
private theorem cap_11_15 : capCheck 11 15 9 7 = true := by decide +kernel
private theorem cap_11_16 : capCheck 11 16 9 7 = true := by decide +kernel
private theorem cap_11_17 : capCheck 11 17 9 7 = true := by decide +kernel
private theorem cap_11_18 : capCheck 11 18 9 7 = true := by decide +kernel
private theorem cap_11_19 : capCheck 11 19 9 7 = true := by decide +kernel
private theorem cap_11_20 : capCheck 11 20 9 7 = true := by decide +kernel
private theorem cap_11_21 : capCheck 11 21 9 7 = true := by decide +kernel
private theorem cap_11_22 : capCheck 11 22 9 7 = true := by decide +kernel
private theorem cap_11_23 : capCheck 11 23 9 7 = true := by decide +kernel
private theorem cap_11_24 : capCheck 11 24 9 7 = true := by decide +kernel
private theorem cap_11_25 : capCheck 11 25 9 7 = true := by decide +kernel
private theorem cap_11_26 : capCheck 11 26 9 7 = true := by decide +kernel
private theorem cap_11_27 : capCheck 11 27 9 7 = true := by decide +kernel
private theorem cap_11_28 : capCheck 11 28 9 7 = true := by decide +kernel
private theorem cap_11_29 : capCheck 11 29 9 7 = true := by decide +kernel
private theorem cap_11_30 : capCheck 11 30 9 7 = true := by decide +kernel
private theorem cap_11_31 : capCheck 11 31 9 7 = true := by decide +kernel
private theorem cap_11_32 : capCheck 11 32 9 7 = true := by decide +kernel
private theorem cap_11_33 : capCheck 11 33 9 7 = true := by decide +kernel
theorem caps_11 : CapOK 11 9 7 := by
  intro d hd htop
  change d ≤ 33 at htop
  interval_cases d
  · exact capCheck_sound cap_11_2
  · exact capCheck_sound cap_11_3
  · exact capCheck_sound cap_11_4
  · exact capCheck_sound cap_11_5
  · exact capCheck_sound cap_11_6
  · exact capCheck_sound cap_11_7
  · exact capCheck_sound cap_11_8
  · exact capCheck_sound cap_11_9
  · exact capCheck_sound cap_11_10
  · exact capCheck_sound cap_11_11
  · exact capCheck_sound cap_11_12
  · exact capCheck_sound cap_11_13
  · exact capCheck_sound cap_11_14
  · exact capCheck_sound cap_11_15
  · exact capCheck_sound cap_11_16
  · exact capCheck_sound cap_11_17
  · exact capCheck_sound cap_11_18
  · exact capCheck_sound cap_11_19
  · exact capCheck_sound cap_11_20
  · exact capCheck_sound cap_11_21
  · exact capCheck_sound cap_11_22
  · exact capCheck_sound cap_11_23
  · exact capCheck_sound cap_11_24
  · exact capCheck_sound cap_11_25
  · exact capCheck_sound cap_11_26
  · exact capCheck_sound cap_11_27
  · exact capCheck_sound cap_11_28
  · exact capCheck_sound cap_11_29
  · exact capCheck_sound cap_11_30
  · exact capCheck_sound cap_11_31
  · exact capCheck_sound cap_11_32
  · exact capCheck_sound cap_11_33


theorem cert_62_2 : coreCheck r062 2 = true := by decide +kernel
theorem cert_62_3 : coreCheck r062 3 = true := by decide +kernel
theorem cert_62_4 : coreCheck r062 4 = true := by decide +kernel
theorem cert_62_5 : coreCheck r062 5 = true := by decide +kernel
theorem cert_62_6 : coreCheck r062 6 = true := by decide +kernel
theorem cert_62_7 : coreCheck r062 7 = true := by decide +kernel
theorem cert_62_8 : coreCheck r062 8 = true := by decide +kernel
theorem cert_62_9 : coreCheck r062 9 = true := by decide +kernel
theorem cert_62_10 : coreCheck r062 10 = true := by decide +kernel
theorem cert_62_11 : coreCheck r062 11 = true := by decide +kernel
theorem cert_62_12 : coreCheck r062 12 = true := by decide +kernel
theorem cert_62_13 : coreCheck r062 13 = true := by decide +kernel
theorem cert_62_14 : coreCheck r062 14 = true := by decide +kernel
theorem cert_62_15 : coreCheck r062 15 = true := by decide +kernel
theorem cert_62_16 : coreCheck r062 16 = true := by decide +kernel
theorem cert_62_17 : coreCheck r062 17 = true := by decide +kernel
theorem cert_62_18 : coreCheck r062 18 = true := by decide +kernel
theorem cert_62_19 : coreCheck r062 19 = true := by decide +kernel
theorem cert_62_20 : coreCheck r062 20 = true := by decide +kernel
theorem cert_62_21 : coreCheck r062 21 = true := by decide +kernel
theorem cert_62_22 : coreCheck r062 22 = true := by decide +kernel
theorem cert_62_23 : coreCheck r062 23 = true := by decide +kernel
theorem cert_62_24 : coreCheck r062 24 = true := by decide +kernel
theorem cert_62_25 : coreCheck r062 25 = true := by decide +kernel
theorem cert_62_26 : coreCheck r062 26 = true := by decide +kernel
theorem cert_62_27 : coreCheck r062 27 = true := by decide +kernel
theorem cert_62_28 : coreCheck r062 28 = true := by decide +kernel
theorem cert_62_29 : coreCheck r062 29 = true := by decide +kernel
theorem cert_62_30 : coreCheck r062 30 = true := by decide +kernel
theorem cert_62_31 : coreCheck r062 31 = true := by decide +kernel
theorem cert_62_32 : coreCheck r062 32 = true := by decide +kernel
theorem cert_62_33 : coreCheck r062 33 = true := by decide +kernel
theorem result_62 : CoreResult r062 := by
  refine ⟨caps_11,?_⟩
  intro d hd htop
  change d ≤ 33 at htop
  interval_cases d
  · exact cert_62_2
  · exact cert_62_3
  · exact cert_62_4
  · exact cert_62_5
  · exact cert_62_6
  · exact cert_62_7
  · exact cert_62_8
  · exact cert_62_9
  · exact cert_62_10
  · exact cert_62_11
  · exact cert_62_12
  · exact cert_62_13
  · exact cert_62_14
  · exact cert_62_15
  · exact cert_62_16
  · exact cert_62_17
  · exact cert_62_18
  · exact cert_62_19
  · exact cert_62_20
  · exact cert_62_21
  · exact cert_62_22
  · exact cert_62_23
  · exact cert_62_24
  · exact cert_62_25
  · exact cert_62_26
  · exact cert_62_27
  · exact cert_62_28
  · exact cert_62_29
  · exact cert_62_30
  · exact cert_62_31
  · exact cert_62_32
  · exact cert_62_33


theorem cert_63_2 : coreCheck r063 2 = true := by decide +kernel
theorem cert_63_3 : coreCheck r063 3 = true := by decide +kernel
theorem cert_63_4 : coreCheck r063 4 = true := by decide +kernel
theorem cert_63_5 : coreCheck r063 5 = true := by decide +kernel
theorem cert_63_6 : coreCheck r063 6 = true := by decide +kernel
theorem cert_63_7 : coreCheck r063 7 = true := by decide +kernel
theorem cert_63_8 : coreCheck r063 8 = true := by decide +kernel
theorem cert_63_9 : coreCheck r063 9 = true := by decide +kernel
theorem cert_63_10 : coreCheck r063 10 = true := by decide +kernel
theorem cert_63_11 : coreCheck r063 11 = true := by decide +kernel
theorem cert_63_12 : coreCheck r063 12 = true := by decide +kernel
theorem cert_63_13 : coreCheck r063 13 = true := by decide +kernel
theorem cert_63_14 : coreCheck r063 14 = true := by decide +kernel
theorem cert_63_15 : coreCheck r063 15 = true := by decide +kernel
theorem cert_63_16 : coreCheck r063 16 = true := by decide +kernel
theorem cert_63_17 : coreCheck r063 17 = true := by decide +kernel
theorem cert_63_18 : coreCheck r063 18 = true := by decide +kernel
theorem cert_63_19 : coreCheck r063 19 = true := by decide +kernel
theorem cert_63_20 : coreCheck r063 20 = true := by decide +kernel
theorem cert_63_21 : coreCheck r063 21 = true := by decide +kernel
theorem cert_63_22 : coreCheck r063 22 = true := by decide +kernel
theorem cert_63_23 : coreCheck r063 23 = true := by decide +kernel
theorem cert_63_24 : coreCheck r063 24 = true := by decide +kernel
theorem cert_63_25 : coreCheck r063 25 = true := by decide +kernel
theorem cert_63_26 : coreCheck r063 26 = true := by decide +kernel
theorem cert_63_27 : coreCheck r063 27 = true := by decide +kernel
theorem cert_63_28 : coreCheck r063 28 = true := by decide +kernel
theorem cert_63_29 : coreCheck r063 29 = true := by decide +kernel
theorem cert_63_30 : coreCheck r063 30 = true := by decide +kernel
theorem cert_63_31 : coreCheck r063 31 = true := by decide +kernel
theorem cert_63_32 : coreCheck r063 32 = true := by decide +kernel
theorem cert_63_33 : coreCheck r063 33 = true := by decide +kernel
theorem result_63 : CoreResult r063 := by
  refine ⟨caps_11,?_⟩
  intro d hd htop
  change d ≤ 33 at htop
  interval_cases d
  · exact cert_63_2
  · exact cert_63_3
  · exact cert_63_4
  · exact cert_63_5
  · exact cert_63_6
  · exact cert_63_7
  · exact cert_63_8
  · exact cert_63_9
  · exact cert_63_10
  · exact cert_63_11
  · exact cert_63_12
  · exact cert_63_13
  · exact cert_63_14
  · exact cert_63_15
  · exact cert_63_16
  · exact cert_63_17
  · exact cert_63_18
  · exact cert_63_19
  · exact cert_63_20
  · exact cert_63_21
  · exact cert_63_22
  · exact cert_63_23
  · exact cert_63_24
  · exact cert_63_25
  · exact cert_63_26
  · exact cert_63_27
  · exact cert_63_28
  · exact cert_63_29
  · exact cert_63_30
  · exact cert_63_31
  · exact cert_63_32
  · exact cert_63_33


theorem cert_64_2 : coreCheck r064 2 = true := by decide +kernel
theorem cert_64_3 : coreCheck r064 3 = true := by decide +kernel
theorem cert_64_4 : coreCheck r064 4 = true := by decide +kernel
theorem cert_64_5 : coreCheck r064 5 = true := by decide +kernel
theorem cert_64_6 : coreCheck r064 6 = true := by decide +kernel
theorem cert_64_7 : coreCheck r064 7 = true := by decide +kernel
theorem cert_64_8 : coreCheck r064 8 = true := by decide +kernel
theorem cert_64_9 : coreCheck r064 9 = true := by decide +kernel
theorem cert_64_10 : coreCheck r064 10 = true := by decide +kernel
theorem cert_64_11 : coreCheck r064 11 = true := by decide +kernel
theorem cert_64_12 : coreCheck r064 12 = true := by decide +kernel
theorem cert_64_13 : coreCheck r064 13 = true := by decide +kernel
theorem cert_64_14 : coreCheck r064 14 = true := by decide +kernel
theorem cert_64_15 : coreCheck r064 15 = true := by decide +kernel
theorem cert_64_16 : coreCheck r064 16 = true := by decide +kernel
theorem cert_64_17 : coreCheck r064 17 = true := by decide +kernel
theorem cert_64_18 : coreCheck r064 18 = true := by decide +kernel
theorem cert_64_19 : coreCheck r064 19 = true := by decide +kernel
theorem cert_64_20 : coreCheck r064 20 = true := by decide +kernel
theorem cert_64_21 : coreCheck r064 21 = true := by decide +kernel
theorem cert_64_22 : coreCheck r064 22 = true := by decide +kernel
theorem cert_64_23 : coreCheck r064 23 = true := by decide +kernel
theorem cert_64_24 : coreCheck r064 24 = true := by decide +kernel
theorem cert_64_25 : coreCheck r064 25 = true := by decide +kernel
theorem cert_64_26 : coreCheck r064 26 = true := by decide +kernel
theorem cert_64_27 : coreCheck r064 27 = true := by decide +kernel
theorem cert_64_28 : coreCheck r064 28 = true := by decide +kernel
theorem cert_64_29 : coreCheck r064 29 = true := by decide +kernel
theorem cert_64_30 : coreCheck r064 30 = true := by decide +kernel
theorem cert_64_31 : coreCheck r064 31 = true := by decide +kernel
theorem cert_64_32 : coreCheck r064 32 = true := by decide +kernel
theorem cert_64_33 : coreCheck r064 33 = true := by decide +kernel
theorem result_64 : CoreResult r064 := by
  refine ⟨caps_11,?_⟩
  intro d hd htop
  change d ≤ 33 at htop
  interval_cases d
  · exact cert_64_2
  · exact cert_64_3
  · exact cert_64_4
  · exact cert_64_5
  · exact cert_64_6
  · exact cert_64_7
  · exact cert_64_8
  · exact cert_64_9
  · exact cert_64_10
  · exact cert_64_11
  · exact cert_64_12
  · exact cert_64_13
  · exact cert_64_14
  · exact cert_64_15
  · exact cert_64_16
  · exact cert_64_17
  · exact cert_64_18
  · exact cert_64_19
  · exact cert_64_20
  · exact cert_64_21
  · exact cert_64_22
  · exact cert_64_23
  · exact cert_64_24
  · exact cert_64_25
  · exact cert_64_26
  · exact cert_64_27
  · exact cert_64_28
  · exact cert_64_29
  · exact cert_64_30
  · exact cert_64_31
  · exact cert_64_32
  · exact cert_64_33


theorem cert_65_2 : coreCheck r065 2 = true := by decide +kernel
theorem cert_65_3 : coreCheck r065 3 = true := by decide +kernel
theorem cert_65_4 : coreCheck r065 4 = true := by decide +kernel
theorem cert_65_5 : coreCheck r065 5 = true := by decide +kernel
theorem cert_65_6 : coreCheck r065 6 = true := by decide +kernel
theorem cert_65_7 : coreCheck r065 7 = true := by decide +kernel
theorem cert_65_8 : coreCheck r065 8 = true := by decide +kernel
theorem cert_65_9 : coreCheck r065 9 = true := by decide +kernel
theorem cert_65_10 : coreCheck r065 10 = true := by decide +kernel
theorem cert_65_11 : coreCheck r065 11 = true := by decide +kernel
theorem cert_65_12 : coreCheck r065 12 = true := by decide +kernel
theorem cert_65_13 : coreCheck r065 13 = true := by decide +kernel
theorem cert_65_14 : coreCheck r065 14 = true := by decide +kernel
theorem cert_65_15 : coreCheck r065 15 = true := by decide +kernel
theorem cert_65_16 : coreCheck r065 16 = true := by decide +kernel
theorem cert_65_17 : coreCheck r065 17 = true := by decide +kernel
theorem cert_65_18 : coreCheck r065 18 = true := by decide +kernel
theorem cert_65_19 : coreCheck r065 19 = true := by decide +kernel
theorem cert_65_20 : coreCheck r065 20 = true := by decide +kernel
theorem cert_65_21 : coreCheck r065 21 = true := by decide +kernel
theorem cert_65_22 : coreCheck r065 22 = true := by decide +kernel
theorem cert_65_23 : coreCheck r065 23 = true := by decide +kernel
theorem cert_65_24 : coreCheck r065 24 = true := by decide +kernel
theorem cert_65_25 : coreCheck r065 25 = true := by decide +kernel
theorem cert_65_26 : coreCheck r065 26 = true := by decide +kernel
theorem cert_65_27 : coreCheck r065 27 = true := by decide +kernel
theorem cert_65_28 : coreCheck r065 28 = true := by decide +kernel
theorem cert_65_29 : coreCheck r065 29 = true := by decide +kernel
theorem cert_65_30 : coreCheck r065 30 = true := by decide +kernel
theorem cert_65_31 : coreCheck r065 31 = true := by decide +kernel
theorem cert_65_32 : coreCheck r065 32 = true := by decide +kernel
theorem cert_65_33 : coreCheck r065 33 = true := by decide +kernel
theorem result_65 : CoreResult r065 := by
  refine ⟨caps_11,?_⟩
  intro d hd htop
  change d ≤ 33 at htop
  interval_cases d
  · exact cert_65_2
  · exact cert_65_3
  · exact cert_65_4
  · exact cert_65_5
  · exact cert_65_6
  · exact cert_65_7
  · exact cert_65_8
  · exact cert_65_9
  · exact cert_65_10
  · exact cert_65_11
  · exact cert_65_12
  · exact cert_65_13
  · exact cert_65_14
  · exact cert_65_15
  · exact cert_65_16
  · exact cert_65_17
  · exact cert_65_18
  · exact cert_65_19
  · exact cert_65_20
  · exact cert_65_21
  · exact cert_65_22
  · exact cert_65_23
  · exact cert_65_24
  · exact cert_65_25
  · exact cert_65_26
  · exact cert_65_27
  · exact cert_65_28
  · exact cert_65_29
  · exact cert_65_30
  · exact cert_65_31
  · exact cert_65_32
  · exact cert_65_33


theorem cert_66_2 : coreCheck r066 2 = true := by decide +kernel
theorem cert_66_3 : coreCheck r066 3 = true := by decide +kernel
theorem cert_66_4 : coreCheck r066 4 = true := by decide +kernel
theorem cert_66_5 : coreCheck r066 5 = true := by decide +kernel
theorem cert_66_6 : coreCheck r066 6 = true := by decide +kernel
theorem cert_66_7 : coreCheck r066 7 = true := by decide +kernel
theorem cert_66_8 : coreCheck r066 8 = true := by decide +kernel
theorem cert_66_9 : coreCheck r066 9 = true := by decide +kernel
theorem cert_66_10 : coreCheck r066 10 = true := by decide +kernel
theorem cert_66_11 : coreCheck r066 11 = true := by decide +kernel
theorem cert_66_12 : coreCheck r066 12 = true := by decide +kernel
theorem cert_66_13 : coreCheck r066 13 = true := by decide +kernel
theorem cert_66_14 : coreCheck r066 14 = true := by decide +kernel
theorem cert_66_15 : coreCheck r066 15 = true := by decide +kernel
theorem cert_66_16 : coreCheck r066 16 = true := by decide +kernel
theorem cert_66_17 : coreCheck r066 17 = true := by decide +kernel
theorem cert_66_18 : coreCheck r066 18 = true := by decide +kernel
theorem cert_66_19 : coreCheck r066 19 = true := by decide +kernel
theorem cert_66_20 : coreCheck r066 20 = true := by decide +kernel
theorem cert_66_21 : coreCheck r066 21 = true := by decide +kernel
theorem cert_66_22 : coreCheck r066 22 = true := by decide +kernel
theorem cert_66_23 : coreCheck r066 23 = true := by decide +kernel
theorem cert_66_24 : coreCheck r066 24 = true := by decide +kernel
theorem cert_66_25 : coreCheck r066 25 = true := by decide +kernel
theorem cert_66_26 : coreCheck r066 26 = true := by decide +kernel
theorem cert_66_27 : coreCheck r066 27 = true := by decide +kernel
theorem cert_66_28 : coreCheck r066 28 = true := by decide +kernel
theorem cert_66_29 : coreCheck r066 29 = true := by decide +kernel
theorem cert_66_30 : coreCheck r066 30 = true := by decide +kernel
theorem cert_66_31 : coreCheck r066 31 = true := by decide +kernel
theorem cert_66_32 : coreCheck r066 32 = true := by decide +kernel
theorem cert_66_33 : coreCheck r066 33 = true := by decide +kernel
theorem result_66 : CoreResult r066 := by
  refine ⟨caps_11,?_⟩
  intro d hd htop
  change d ≤ 33 at htop
  interval_cases d
  · exact cert_66_2
  · exact cert_66_3
  · exact cert_66_4
  · exact cert_66_5
  · exact cert_66_6
  · exact cert_66_7
  · exact cert_66_8
  · exact cert_66_9
  · exact cert_66_10
  · exact cert_66_11
  · exact cert_66_12
  · exact cert_66_13
  · exact cert_66_14
  · exact cert_66_15
  · exact cert_66_16
  · exact cert_66_17
  · exact cert_66_18
  · exact cert_66_19
  · exact cert_66_20
  · exact cert_66_21
  · exact cert_66_22
  · exact cert_66_23
  · exact cert_66_24
  · exact cert_66_25
  · exact cert_66_26
  · exact cert_66_27
  · exact cert_66_28
  · exact cert_66_29
  · exact cert_66_30
  · exact cert_66_31
  · exact cert_66_32
  · exact cert_66_33


theorem cert_67_2 : coreCheck r067 2 = true := by decide +kernel
theorem cert_67_3 : coreCheck r067 3 = true := by decide +kernel
theorem cert_67_4 : coreCheck r067 4 = true := by decide +kernel
theorem cert_67_5 : coreCheck r067 5 = true := by decide +kernel
theorem cert_67_6 : coreCheck r067 6 = true := by decide +kernel
theorem cert_67_7 : coreCheck r067 7 = true := by decide +kernel
theorem cert_67_8 : coreCheck r067 8 = true := by decide +kernel
theorem cert_67_9 : coreCheck r067 9 = true := by decide +kernel
theorem cert_67_10 : coreCheck r067 10 = true := by decide +kernel
theorem cert_67_11 : coreCheck r067 11 = true := by decide +kernel
theorem cert_67_12 : coreCheck r067 12 = true := by decide +kernel
theorem cert_67_13 : coreCheck r067 13 = true := by decide +kernel
theorem cert_67_14 : coreCheck r067 14 = true := by decide +kernel
theorem cert_67_15 : coreCheck r067 15 = true := by decide +kernel
theorem cert_67_16 : coreCheck r067 16 = true := by decide +kernel
theorem cert_67_17 : coreCheck r067 17 = true := by decide +kernel
theorem cert_67_18 : coreCheck r067 18 = true := by decide +kernel
theorem cert_67_19 : coreCheck r067 19 = true := by decide +kernel
theorem cert_67_20 : coreCheck r067 20 = true := by decide +kernel
theorem cert_67_21 : coreCheck r067 21 = true := by decide +kernel
theorem cert_67_22 : coreCheck r067 22 = true := by decide +kernel
theorem cert_67_23 : coreCheck r067 23 = true := by decide +kernel
theorem cert_67_24 : coreCheck r067 24 = true := by decide +kernel
theorem cert_67_25 : coreCheck r067 25 = true := by decide +kernel
theorem cert_67_26 : coreCheck r067 26 = true := by decide +kernel
theorem cert_67_27 : coreCheck r067 27 = true := by decide +kernel
theorem cert_67_28 : coreCheck r067 28 = true := by decide +kernel
theorem cert_67_29 : coreCheck r067 29 = true := by decide +kernel
theorem cert_67_30 : coreCheck r067 30 = true := by decide +kernel
theorem cert_67_31 : coreCheck r067 31 = true := by decide +kernel
theorem cert_67_32 : coreCheck r067 32 = true := by decide +kernel
theorem cert_67_33 : coreCheck r067 33 = true := by decide +kernel
theorem result_67 : CoreResult r067 := by
  refine ⟨caps_11,?_⟩
  intro d hd htop
  change d ≤ 33 at htop
  interval_cases d
  · exact cert_67_2
  · exact cert_67_3
  · exact cert_67_4
  · exact cert_67_5
  · exact cert_67_6
  · exact cert_67_7
  · exact cert_67_8
  · exact cert_67_9
  · exact cert_67_10
  · exact cert_67_11
  · exact cert_67_12
  · exact cert_67_13
  · exact cert_67_14
  · exact cert_67_15
  · exact cert_67_16
  · exact cert_67_17
  · exact cert_67_18
  · exact cert_67_19
  · exact cert_67_20
  · exact cert_67_21
  · exact cert_67_22
  · exact cert_67_23
  · exact cert_67_24
  · exact cert_67_25
  · exact cert_67_26
  · exact cert_67_27
  · exact cert_67_28
  · exact cert_67_29
  · exact cert_67_30
  · exact cert_67_31
  · exact cert_67_32
  · exact cert_67_33


theorem cert_68_2 : coreCheck r068 2 = true := by decide +kernel
theorem cert_68_3 : coreCheck r068 3 = true := by decide +kernel
theorem cert_68_4 : coreCheck r068 4 = true := by decide +kernel
theorem cert_68_5 : coreCheck r068 5 = true := by decide +kernel
theorem cert_68_6 : coreCheck r068 6 = true := by decide +kernel
theorem cert_68_7 : coreCheck r068 7 = true := by decide +kernel
theorem cert_68_8 : coreCheck r068 8 = true := by decide +kernel
theorem cert_68_9 : coreCheck r068 9 = true := by decide +kernel
theorem cert_68_10 : coreCheck r068 10 = true := by decide +kernel
theorem cert_68_11 : coreCheck r068 11 = true := by decide +kernel
theorem cert_68_12 : coreCheck r068 12 = true := by decide +kernel
theorem cert_68_13 : coreCheck r068 13 = true := by decide +kernel
theorem cert_68_14 : coreCheck r068 14 = true := by decide +kernel
theorem cert_68_15 : coreCheck r068 15 = true := by decide +kernel
theorem cert_68_16 : coreCheck r068 16 = true := by decide +kernel
theorem cert_68_17 : coreCheck r068 17 = true := by decide +kernel
theorem cert_68_18 : coreCheck r068 18 = true := by decide +kernel
theorem cert_68_19 : coreCheck r068 19 = true := by decide +kernel
theorem cert_68_20 : coreCheck r068 20 = true := by decide +kernel
theorem cert_68_21 : coreCheck r068 21 = true := by decide +kernel
theorem cert_68_22 : coreCheck r068 22 = true := by decide +kernel
theorem cert_68_23 : coreCheck r068 23 = true := by decide +kernel
theorem cert_68_24 : coreCheck r068 24 = true := by decide +kernel
theorem cert_68_25 : coreCheck r068 25 = true := by decide +kernel
theorem cert_68_26 : coreCheck r068 26 = true := by decide +kernel
theorem cert_68_27 : coreCheck r068 27 = true := by decide +kernel
theorem cert_68_28 : coreCheck r068 28 = true := by decide +kernel
theorem cert_68_29 : coreCheck r068 29 = true := by decide +kernel
theorem cert_68_30 : coreCheck r068 30 = true := by decide +kernel
theorem cert_68_31 : coreCheck r068 31 = true := by decide +kernel
theorem cert_68_32 : coreCheck r068 32 = true := by decide +kernel
theorem cert_68_33 : coreCheck r068 33 = true := by decide +kernel
theorem result_68 : CoreResult r068 := by
  refine ⟨caps_11,?_⟩
  intro d hd htop
  change d ≤ 33 at htop
  interval_cases d
  · exact cert_68_2
  · exact cert_68_3
  · exact cert_68_4
  · exact cert_68_5
  · exact cert_68_6
  · exact cert_68_7
  · exact cert_68_8
  · exact cert_68_9
  · exact cert_68_10
  · exact cert_68_11
  · exact cert_68_12
  · exact cert_68_13
  · exact cert_68_14
  · exact cert_68_15
  · exact cert_68_16
  · exact cert_68_17
  · exact cert_68_18
  · exact cert_68_19
  · exact cert_68_20
  · exact cert_68_21
  · exact cert_68_22
  · exact cert_68_23
  · exact cert_68_24
  · exact cert_68_25
  · exact cert_68_26
  · exact cert_68_27
  · exact cert_68_28
  · exact cert_68_29
  · exact cert_68_30
  · exact cert_68_31
  · exact cert_68_32
  · exact cert_68_33


theorem cert_69_2 : coreCheck r069 2 = true := by decide +kernel
theorem cert_69_3 : coreCheck r069 3 = true := by decide +kernel
theorem cert_69_4 : coreCheck r069 4 = true := by decide +kernel
theorem cert_69_5 : coreCheck r069 5 = true := by decide +kernel
theorem cert_69_6 : coreCheck r069 6 = true := by decide +kernel
theorem cert_69_7 : coreCheck r069 7 = true := by decide +kernel
theorem cert_69_8 : coreCheck r069 8 = true := by decide +kernel
theorem cert_69_9 : coreCheck r069 9 = true := by decide +kernel
theorem cert_69_10 : coreCheck r069 10 = true := by decide +kernel
theorem cert_69_11 : coreCheck r069 11 = true := by decide +kernel
theorem cert_69_12 : coreCheck r069 12 = true := by decide +kernel
theorem cert_69_13 : coreCheck r069 13 = true := by decide +kernel
theorem cert_69_14 : coreCheck r069 14 = true := by decide +kernel
theorem cert_69_15 : coreCheck r069 15 = true := by decide +kernel
theorem cert_69_16 : coreCheck r069 16 = true := by decide +kernel
theorem cert_69_17 : coreCheck r069 17 = true := by decide +kernel
theorem cert_69_18 : coreCheck r069 18 = true := by decide +kernel
theorem cert_69_19 : coreCheck r069 19 = true := by decide +kernel
theorem cert_69_20 : coreCheck r069 20 = true := by decide +kernel
theorem cert_69_21 : coreCheck r069 21 = true := by decide +kernel
theorem cert_69_22 : coreCheck r069 22 = true := by decide +kernel
theorem cert_69_23 : coreCheck r069 23 = true := by decide +kernel
theorem cert_69_24 : coreCheck r069 24 = true := by decide +kernel
theorem cert_69_25 : coreCheck r069 25 = true := by decide +kernel
theorem cert_69_26 : coreCheck r069 26 = true := by decide +kernel
theorem cert_69_27 : coreCheck r069 27 = true := by decide +kernel
theorem cert_69_28 : coreCheck r069 28 = true := by decide +kernel
theorem cert_69_29 : coreCheck r069 29 = true := by decide +kernel
theorem cert_69_30 : coreCheck r069 30 = true := by decide +kernel
theorem cert_69_31 : coreCheck r069 31 = true := by decide +kernel
theorem cert_69_32 : coreCheck r069 32 = true := by decide +kernel
theorem cert_69_33 : coreCheck r069 33 = true := by decide +kernel
theorem result_69 : CoreResult r069 := by
  refine ⟨caps_11,?_⟩
  intro d hd htop
  change d ≤ 33 at htop
  interval_cases d
  · exact cert_69_2
  · exact cert_69_3
  · exact cert_69_4
  · exact cert_69_5
  · exact cert_69_6
  · exact cert_69_7
  · exact cert_69_8
  · exact cert_69_9
  · exact cert_69_10
  · exact cert_69_11
  · exact cert_69_12
  · exact cert_69_13
  · exact cert_69_14
  · exact cert_69_15
  · exact cert_69_16
  · exact cert_69_17
  · exact cert_69_18
  · exact cert_69_19
  · exact cert_69_20
  · exact cert_69_21
  · exact cert_69_22
  · exact cert_69_23
  · exact cert_69_24
  · exact cert_69_25
  · exact cert_69_26
  · exact cert_69_27
  · exact cert_69_28
  · exact cert_69_29
  · exact cert_69_30
  · exact cert_69_31
  · exact cert_69_32
  · exact cert_69_33

theorem results_g11 (i : ℕ) (hi : i < (recordsFor 11).size) : CoreResult (recordAt 11 i) := by
  change i < 8 at hi
  interval_cases i
  · exact result_62
  · exact result_63
  · exact result_64
  · exact result_65
  · exact result_66
  · exact result_67
  · exact result_68
  · exact result_69
end MO121687.FiniteGrid
