import CoreResult
import Mathlib.Tactic.IntervalCases

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000


private theorem cap_13_2 : capCheck 13 2 10 8 = true := by decide +kernel
private theorem cap_13_3 : capCheck 13 3 10 8 = true := by decide +kernel
private theorem cap_13_4 : capCheck 13 4 10 8 = true := by decide +kernel
private theorem cap_13_5 : capCheck 13 5 10 8 = true := by decide +kernel
private theorem cap_13_6 : capCheck 13 6 10 8 = true := by decide +kernel
private theorem cap_13_7 : capCheck 13 7 10 8 = true := by decide +kernel
private theorem cap_13_8 : capCheck 13 8 10 8 = true := by decide +kernel
private theorem cap_13_9 : capCheck 13 9 10 8 = true := by decide +kernel
private theorem cap_13_10 : capCheck 13 10 10 8 = true := by decide +kernel
private theorem cap_13_11 : capCheck 13 11 10 8 = true := by decide +kernel
private theorem cap_13_12 : capCheck 13 12 10 8 = true := by decide +kernel
private theorem cap_13_13 : capCheck 13 13 10 8 = true := by decide +kernel
private theorem cap_13_14 : capCheck 13 14 10 8 = true := by decide +kernel
private theorem cap_13_15 : capCheck 13 15 10 8 = true := by decide +kernel
private theorem cap_13_16 : capCheck 13 16 10 8 = true := by decide +kernel
private theorem cap_13_17 : capCheck 13 17 10 8 = true := by decide +kernel
private theorem cap_13_18 : capCheck 13 18 10 8 = true := by decide +kernel
private theorem cap_13_19 : capCheck 13 19 10 8 = true := by decide +kernel
private theorem cap_13_20 : capCheck 13 20 10 8 = true := by decide +kernel
private theorem cap_13_21 : capCheck 13 21 10 8 = true := by decide +kernel
private theorem cap_13_22 : capCheck 13 22 10 8 = true := by decide +kernel
private theorem cap_13_23 : capCheck 13 23 10 8 = true := by decide +kernel
private theorem cap_13_24 : capCheck 13 24 10 8 = true := by decide +kernel
private theorem cap_13_25 : capCheck 13 25 10 8 = true := by decide +kernel
private theorem cap_13_26 : capCheck 13 26 10 8 = true := by decide +kernel
private theorem cap_13_27 : capCheck 13 27 10 8 = true := by decide +kernel
private theorem cap_13_28 : capCheck 13 28 10 8 = true := by decide +kernel
private theorem cap_13_29 : capCheck 13 29 10 8 = true := by decide +kernel
private theorem cap_13_30 : capCheck 13 30 10 8 = true := by decide +kernel
private theorem cap_13_31 : capCheck 13 31 10 8 = true := by decide +kernel
private theorem cap_13_32 : capCheck 13 32 10 8 = true := by decide +kernel
private theorem cap_13_33 : capCheck 13 33 10 8 = true := by decide +kernel
private theorem cap_13_34 : capCheck 13 34 10 8 = true := by decide +kernel
private theorem cap_13_35 : capCheck 13 35 10 8 = true := by decide +kernel
private theorem cap_13_36 : capCheck 13 36 10 8 = true := by decide +kernel
private theorem cap_13_37 : capCheck 13 37 10 8 = true := by decide +kernel
private theorem cap_13_38 : capCheck 13 38 10 8 = true := by decide +kernel
private theorem cap_13_39 : capCheck 13 39 10 8 = true := by decide +kernel
theorem caps_13 : CapOK 13 10 8 := by
  intro d hd htop
  change d ≤ 39 at htop
  interval_cases d
  · exact capCheck_sound cap_13_2
  · exact capCheck_sound cap_13_3
  · exact capCheck_sound cap_13_4
  · exact capCheck_sound cap_13_5
  · exact capCheck_sound cap_13_6
  · exact capCheck_sound cap_13_7
  · exact capCheck_sound cap_13_8
  · exact capCheck_sound cap_13_9
  · exact capCheck_sound cap_13_10
  · exact capCheck_sound cap_13_11
  · exact capCheck_sound cap_13_12
  · exact capCheck_sound cap_13_13
  · exact capCheck_sound cap_13_14
  · exact capCheck_sound cap_13_15
  · exact capCheck_sound cap_13_16
  · exact capCheck_sound cap_13_17
  · exact capCheck_sound cap_13_18
  · exact capCheck_sound cap_13_19
  · exact capCheck_sound cap_13_20
  · exact capCheck_sound cap_13_21
  · exact capCheck_sound cap_13_22
  · exact capCheck_sound cap_13_23
  · exact capCheck_sound cap_13_24
  · exact capCheck_sound cap_13_25
  · exact capCheck_sound cap_13_26
  · exact capCheck_sound cap_13_27
  · exact capCheck_sound cap_13_28
  · exact capCheck_sound cap_13_29
  · exact capCheck_sound cap_13_30
  · exact capCheck_sound cap_13_31
  · exact capCheck_sound cap_13_32
  · exact capCheck_sound cap_13_33
  · exact capCheck_sound cap_13_34
  · exact capCheck_sound cap_13_35
  · exact capCheck_sound cap_13_36
  · exact capCheck_sound cap_13_37
  · exact capCheck_sound cap_13_38
  · exact capCheck_sound cap_13_39


theorem cert_77_2 : coreCheck r077 2 = true := by decide +kernel
theorem cert_77_3 : coreCheck r077 3 = true := by decide +kernel
theorem cert_77_4 : coreCheck r077 4 = true := by decide +kernel
theorem cert_77_5 : coreCheck r077 5 = true := by decide +kernel
theorem cert_77_6 : coreCheck r077 6 = true := by decide +kernel
theorem cert_77_7 : coreCheck r077 7 = true := by decide +kernel
theorem cert_77_8 : coreCheck r077 8 = true := by decide +kernel
theorem cert_77_9 : coreCheck r077 9 = true := by decide +kernel
theorem cert_77_10 : coreCheck r077 10 = true := by decide +kernel
theorem cert_77_11 : coreCheck r077 11 = true := by decide +kernel
theorem cert_77_12 : coreCheck r077 12 = true := by decide +kernel
theorem cert_77_13 : coreCheck r077 13 = true := by decide +kernel
theorem cert_77_14 : coreCheck r077 14 = true := by decide +kernel
theorem cert_77_15 : coreCheck r077 15 = true := by decide +kernel
theorem cert_77_16 : coreCheck r077 16 = true := by decide +kernel
theorem cert_77_17 : coreCheck r077 17 = true := by decide +kernel
theorem cert_77_18 : coreCheck r077 18 = true := by decide +kernel
theorem cert_77_19 : coreCheck r077 19 = true := by decide +kernel
theorem cert_77_20 : coreCheck r077 20 = true := by decide +kernel
theorem cert_77_21 : coreCheck r077 21 = true := by decide +kernel
theorem cert_77_22 : coreCheck r077 22 = true := by decide +kernel
theorem cert_77_23 : coreCheck r077 23 = true := by decide +kernel
theorem cert_77_24 : coreCheck r077 24 = true := by decide +kernel
theorem cert_77_25 : coreCheck r077 25 = true := by decide +kernel
theorem cert_77_26 : coreCheck r077 26 = true := by decide +kernel
theorem cert_77_27 : coreCheck r077 27 = true := by decide +kernel
theorem cert_77_28 : coreCheck r077 28 = true := by decide +kernel
theorem cert_77_29 : coreCheck r077 29 = true := by decide +kernel
theorem cert_77_30 : coreCheck r077 30 = true := by decide +kernel
theorem cert_77_31 : coreCheck r077 31 = true := by decide +kernel
theorem cert_77_32 : coreCheck r077 32 = true := by decide +kernel
theorem cert_77_33 : coreCheck r077 33 = true := by decide +kernel
theorem cert_77_34 : coreCheck r077 34 = true := by decide +kernel
theorem cert_77_35 : coreCheck r077 35 = true := by decide +kernel
theorem cert_77_36 : coreCheck r077 36 = true := by decide +kernel
theorem cert_77_37 : coreCheck r077 37 = true := by decide +kernel
theorem cert_77_38 : coreCheck r077 38 = true := by decide +kernel
theorem cert_77_39 : coreCheck r077 39 = true := by decide +kernel
theorem result_77 : CoreResult r077 := by
  refine ⟨caps_13,?_⟩
  intro d hd htop
  change d ≤ 39 at htop
  interval_cases d
  · exact cert_77_2
  · exact cert_77_3
  · exact cert_77_4
  · exact cert_77_5
  · exact cert_77_6
  · exact cert_77_7
  · exact cert_77_8
  · exact cert_77_9
  · exact cert_77_10
  · exact cert_77_11
  · exact cert_77_12
  · exact cert_77_13
  · exact cert_77_14
  · exact cert_77_15
  · exact cert_77_16
  · exact cert_77_17
  · exact cert_77_18
  · exact cert_77_19
  · exact cert_77_20
  · exact cert_77_21
  · exact cert_77_22
  · exact cert_77_23
  · exact cert_77_24
  · exact cert_77_25
  · exact cert_77_26
  · exact cert_77_27
  · exact cert_77_28
  · exact cert_77_29
  · exact cert_77_30
  · exact cert_77_31
  · exact cert_77_32
  · exact cert_77_33
  · exact cert_77_34
  · exact cert_77_35
  · exact cert_77_36
  · exact cert_77_37
  · exact cert_77_38
  · exact cert_77_39


theorem cert_78_2 : coreCheck r078 2 = true := by decide +kernel
theorem cert_78_3 : coreCheck r078 3 = true := by decide +kernel
theorem cert_78_4 : coreCheck r078 4 = true := by decide +kernel
theorem cert_78_5 : coreCheck r078 5 = true := by decide +kernel
theorem cert_78_6 : coreCheck r078 6 = true := by decide +kernel
theorem cert_78_7 : coreCheck r078 7 = true := by decide +kernel
theorem cert_78_8 : coreCheck r078 8 = true := by decide +kernel
theorem cert_78_9 : coreCheck r078 9 = true := by decide +kernel
theorem cert_78_10 : coreCheck r078 10 = true := by decide +kernel
theorem cert_78_11 : coreCheck r078 11 = true := by decide +kernel
theorem cert_78_12 : coreCheck r078 12 = true := by decide +kernel
theorem cert_78_13 : coreCheck r078 13 = true := by decide +kernel
theorem cert_78_14 : coreCheck r078 14 = true := by decide +kernel
theorem cert_78_15 : coreCheck r078 15 = true := by decide +kernel
theorem cert_78_16 : coreCheck r078 16 = true := by decide +kernel
theorem cert_78_17 : coreCheck r078 17 = true := by decide +kernel
theorem cert_78_18 : coreCheck r078 18 = true := by decide +kernel
theorem cert_78_19 : coreCheck r078 19 = true := by decide +kernel
theorem cert_78_20 : coreCheck r078 20 = true := by decide +kernel
theorem cert_78_21 : coreCheck r078 21 = true := by decide +kernel
theorem cert_78_22 : coreCheck r078 22 = true := by decide +kernel
theorem cert_78_23 : coreCheck r078 23 = true := by decide +kernel
theorem cert_78_24 : coreCheck r078 24 = true := by decide +kernel
theorem cert_78_25 : coreCheck r078 25 = true := by decide +kernel
theorem cert_78_26 : coreCheck r078 26 = true := by decide +kernel
theorem cert_78_27 : coreCheck r078 27 = true := by decide +kernel
theorem cert_78_28 : coreCheck r078 28 = true := by decide +kernel
theorem cert_78_29 : coreCheck r078 29 = true := by decide +kernel
theorem cert_78_30 : coreCheck r078 30 = true := by decide +kernel
theorem cert_78_31 : coreCheck r078 31 = true := by decide +kernel
theorem cert_78_32 : coreCheck r078 32 = true := by decide +kernel
theorem cert_78_33 : coreCheck r078 33 = true := by decide +kernel
theorem cert_78_34 : coreCheck r078 34 = true := by decide +kernel
theorem cert_78_35 : coreCheck r078 35 = true := by decide +kernel
theorem cert_78_36 : coreCheck r078 36 = true := by decide +kernel
theorem cert_78_37 : coreCheck r078 37 = true := by decide +kernel
theorem cert_78_38 : coreCheck r078 38 = true := by decide +kernel
theorem cert_78_39 : coreCheck r078 39 = true := by decide +kernel
theorem result_78 : CoreResult r078 := by
  refine ⟨caps_13,?_⟩
  intro d hd htop
  change d ≤ 39 at htop
  interval_cases d
  · exact cert_78_2
  · exact cert_78_3
  · exact cert_78_4
  · exact cert_78_5
  · exact cert_78_6
  · exact cert_78_7
  · exact cert_78_8
  · exact cert_78_9
  · exact cert_78_10
  · exact cert_78_11
  · exact cert_78_12
  · exact cert_78_13
  · exact cert_78_14
  · exact cert_78_15
  · exact cert_78_16
  · exact cert_78_17
  · exact cert_78_18
  · exact cert_78_19
  · exact cert_78_20
  · exact cert_78_21
  · exact cert_78_22
  · exact cert_78_23
  · exact cert_78_24
  · exact cert_78_25
  · exact cert_78_26
  · exact cert_78_27
  · exact cert_78_28
  · exact cert_78_29
  · exact cert_78_30
  · exact cert_78_31
  · exact cert_78_32
  · exact cert_78_33
  · exact cert_78_34
  · exact cert_78_35
  · exact cert_78_36
  · exact cert_78_37
  · exact cert_78_38
  · exact cert_78_39


theorem cert_79_2 : coreCheck r079 2 = true := by decide +kernel
theorem cert_79_3 : coreCheck r079 3 = true := by decide +kernel
theorem cert_79_4 : coreCheck r079 4 = true := by decide +kernel
theorem cert_79_5 : coreCheck r079 5 = true := by decide +kernel
theorem cert_79_6 : coreCheck r079 6 = true := by decide +kernel
theorem cert_79_7 : coreCheck r079 7 = true := by decide +kernel
theorem cert_79_8 : coreCheck r079 8 = true := by decide +kernel
theorem cert_79_9 : coreCheck r079 9 = true := by decide +kernel
theorem cert_79_10 : coreCheck r079 10 = true := by decide +kernel
theorem cert_79_11 : coreCheck r079 11 = true := by decide +kernel
theorem cert_79_12 : coreCheck r079 12 = true := by decide +kernel
theorem cert_79_13 : coreCheck r079 13 = true := by decide +kernel
theorem cert_79_14 : coreCheck r079 14 = true := by decide +kernel
theorem cert_79_15 : coreCheck r079 15 = true := by decide +kernel
theorem cert_79_16 : coreCheck r079 16 = true := by decide +kernel
theorem cert_79_17 : coreCheck r079 17 = true := by decide +kernel
theorem cert_79_18 : coreCheck r079 18 = true := by decide +kernel
theorem cert_79_19 : coreCheck r079 19 = true := by decide +kernel
theorem cert_79_20 : coreCheck r079 20 = true := by decide +kernel
theorem cert_79_21 : coreCheck r079 21 = true := by decide +kernel
theorem cert_79_22 : coreCheck r079 22 = true := by decide +kernel
theorem cert_79_23 : coreCheck r079 23 = true := by decide +kernel
theorem cert_79_24 : coreCheck r079 24 = true := by decide +kernel
theorem cert_79_25 : coreCheck r079 25 = true := by decide +kernel
theorem cert_79_26 : coreCheck r079 26 = true := by decide +kernel
theorem cert_79_27 : coreCheck r079 27 = true := by decide +kernel
theorem cert_79_28 : coreCheck r079 28 = true := by decide +kernel
theorem cert_79_29 : coreCheck r079 29 = true := by decide +kernel
theorem cert_79_30 : coreCheck r079 30 = true := by decide +kernel
theorem cert_79_31 : coreCheck r079 31 = true := by decide +kernel
theorem cert_79_32 : coreCheck r079 32 = true := by decide +kernel
theorem cert_79_33 : coreCheck r079 33 = true := by decide +kernel
theorem cert_79_34 : coreCheck r079 34 = true := by decide +kernel
theorem cert_79_35 : coreCheck r079 35 = true := by decide +kernel
theorem cert_79_36 : coreCheck r079 36 = true := by decide +kernel
theorem cert_79_37 : coreCheck r079 37 = true := by decide +kernel
theorem cert_79_38 : coreCheck r079 38 = true := by decide +kernel
theorem cert_79_39 : coreCheck r079 39 = true := by decide +kernel
theorem result_79 : CoreResult r079 := by
  refine ⟨caps_13,?_⟩
  intro d hd htop
  change d ≤ 39 at htop
  interval_cases d
  · exact cert_79_2
  · exact cert_79_3
  · exact cert_79_4
  · exact cert_79_5
  · exact cert_79_6
  · exact cert_79_7
  · exact cert_79_8
  · exact cert_79_9
  · exact cert_79_10
  · exact cert_79_11
  · exact cert_79_12
  · exact cert_79_13
  · exact cert_79_14
  · exact cert_79_15
  · exact cert_79_16
  · exact cert_79_17
  · exact cert_79_18
  · exact cert_79_19
  · exact cert_79_20
  · exact cert_79_21
  · exact cert_79_22
  · exact cert_79_23
  · exact cert_79_24
  · exact cert_79_25
  · exact cert_79_26
  · exact cert_79_27
  · exact cert_79_28
  · exact cert_79_29
  · exact cert_79_30
  · exact cert_79_31
  · exact cert_79_32
  · exact cert_79_33
  · exact cert_79_34
  · exact cert_79_35
  · exact cert_79_36
  · exact cert_79_37
  · exact cert_79_38
  · exact cert_79_39


theorem cert_80_2 : coreCheck r080 2 = true := by decide +kernel
theorem cert_80_3 : coreCheck r080 3 = true := by decide +kernel
theorem cert_80_4 : coreCheck r080 4 = true := by decide +kernel
theorem cert_80_5 : coreCheck r080 5 = true := by decide +kernel
theorem cert_80_6 : coreCheck r080 6 = true := by decide +kernel
theorem cert_80_7 : coreCheck r080 7 = true := by decide +kernel
theorem cert_80_8 : coreCheck r080 8 = true := by decide +kernel
theorem cert_80_9 : coreCheck r080 9 = true := by decide +kernel
theorem cert_80_10 : coreCheck r080 10 = true := by decide +kernel
theorem cert_80_11 : coreCheck r080 11 = true := by decide +kernel
theorem cert_80_12 : coreCheck r080 12 = true := by decide +kernel
theorem cert_80_13 : coreCheck r080 13 = true := by decide +kernel
theorem cert_80_14 : coreCheck r080 14 = true := by decide +kernel
theorem cert_80_15 : coreCheck r080 15 = true := by decide +kernel
theorem cert_80_16 : coreCheck r080 16 = true := by decide +kernel
theorem cert_80_17 : coreCheck r080 17 = true := by decide +kernel
theorem cert_80_18 : coreCheck r080 18 = true := by decide +kernel
theorem cert_80_19 : coreCheck r080 19 = true := by decide +kernel
theorem cert_80_20 : coreCheck r080 20 = true := by decide +kernel
theorem cert_80_21 : coreCheck r080 21 = true := by decide +kernel
theorem cert_80_22 : coreCheck r080 22 = true := by decide +kernel
theorem cert_80_23 : coreCheck r080 23 = true := by decide +kernel
theorem cert_80_24 : coreCheck r080 24 = true := by decide +kernel
theorem cert_80_25 : coreCheck r080 25 = true := by decide +kernel
theorem cert_80_26 : coreCheck r080 26 = true := by decide +kernel
theorem cert_80_27 : coreCheck r080 27 = true := by decide +kernel
theorem cert_80_28 : coreCheck r080 28 = true := by decide +kernel
theorem cert_80_29 : coreCheck r080 29 = true := by decide +kernel
theorem cert_80_30 : coreCheck r080 30 = true := by decide +kernel
theorem cert_80_31 : coreCheck r080 31 = true := by decide +kernel
theorem cert_80_32 : coreCheck r080 32 = true := by decide +kernel
theorem cert_80_33 : coreCheck r080 33 = true := by decide +kernel
theorem cert_80_34 : coreCheck r080 34 = true := by decide +kernel
theorem cert_80_35 : coreCheck r080 35 = true := by decide +kernel
theorem cert_80_36 : coreCheck r080 36 = true := by decide +kernel
theorem cert_80_37 : coreCheck r080 37 = true := by decide +kernel
theorem cert_80_38 : coreCheck r080 38 = true := by decide +kernel
theorem cert_80_39 : coreCheck r080 39 = true := by decide +kernel
theorem result_80 : CoreResult r080 := by
  refine ⟨caps_13,?_⟩
  intro d hd htop
  change d ≤ 39 at htop
  interval_cases d
  · exact cert_80_2
  · exact cert_80_3
  · exact cert_80_4
  · exact cert_80_5
  · exact cert_80_6
  · exact cert_80_7
  · exact cert_80_8
  · exact cert_80_9
  · exact cert_80_10
  · exact cert_80_11
  · exact cert_80_12
  · exact cert_80_13
  · exact cert_80_14
  · exact cert_80_15
  · exact cert_80_16
  · exact cert_80_17
  · exact cert_80_18
  · exact cert_80_19
  · exact cert_80_20
  · exact cert_80_21
  · exact cert_80_22
  · exact cert_80_23
  · exact cert_80_24
  · exact cert_80_25
  · exact cert_80_26
  · exact cert_80_27
  · exact cert_80_28
  · exact cert_80_29
  · exact cert_80_30
  · exact cert_80_31
  · exact cert_80_32
  · exact cert_80_33
  · exact cert_80_34
  · exact cert_80_35
  · exact cert_80_36
  · exact cert_80_37
  · exact cert_80_38
  · exact cert_80_39


theorem cert_81_2 : coreCheck r081 2 = true := by decide +kernel
theorem cert_81_3 : coreCheck r081 3 = true := by decide +kernel
theorem cert_81_4 : coreCheck r081 4 = true := by decide +kernel
theorem cert_81_5 : coreCheck r081 5 = true := by decide +kernel
theorem cert_81_6 : coreCheck r081 6 = true := by decide +kernel
theorem cert_81_7 : coreCheck r081 7 = true := by decide +kernel
theorem cert_81_8 : coreCheck r081 8 = true := by decide +kernel
theorem cert_81_9 : coreCheck r081 9 = true := by decide +kernel
theorem cert_81_10 : coreCheck r081 10 = true := by decide +kernel
theorem cert_81_11 : coreCheck r081 11 = true := by decide +kernel
theorem cert_81_12 : coreCheck r081 12 = true := by decide +kernel
theorem cert_81_13 : coreCheck r081 13 = true := by decide +kernel
theorem cert_81_14 : coreCheck r081 14 = true := by decide +kernel
theorem cert_81_15 : coreCheck r081 15 = true := by decide +kernel
theorem cert_81_16 : coreCheck r081 16 = true := by decide +kernel
theorem cert_81_17 : coreCheck r081 17 = true := by decide +kernel
theorem cert_81_18 : coreCheck r081 18 = true := by decide +kernel
theorem cert_81_19 : coreCheck r081 19 = true := by decide +kernel
theorem cert_81_20 : coreCheck r081 20 = true := by decide +kernel
theorem cert_81_21 : coreCheck r081 21 = true := by decide +kernel
theorem cert_81_22 : coreCheck r081 22 = true := by decide +kernel
theorem cert_81_23 : coreCheck r081 23 = true := by decide +kernel
theorem cert_81_24 : coreCheck r081 24 = true := by decide +kernel
theorem cert_81_25 : coreCheck r081 25 = true := by decide +kernel
theorem cert_81_26 : coreCheck r081 26 = true := by decide +kernel
theorem cert_81_27 : coreCheck r081 27 = true := by decide +kernel
theorem cert_81_28 : coreCheck r081 28 = true := by decide +kernel
theorem cert_81_29 : coreCheck r081 29 = true := by decide +kernel
theorem cert_81_30 : coreCheck r081 30 = true := by decide +kernel
theorem cert_81_31 : coreCheck r081 31 = true := by decide +kernel
theorem cert_81_32 : coreCheck r081 32 = true := by decide +kernel
theorem cert_81_33 : coreCheck r081 33 = true := by decide +kernel
theorem cert_81_34 : coreCheck r081 34 = true := by decide +kernel
theorem cert_81_35 : coreCheck r081 35 = true := by decide +kernel
theorem cert_81_36 : coreCheck r081 36 = true := by decide +kernel
theorem cert_81_37 : coreCheck r081 37 = true := by decide +kernel
theorem cert_81_38 : coreCheck r081 38 = true := by decide +kernel
theorem cert_81_39 : coreCheck r081 39 = true := by decide +kernel
theorem result_81 : CoreResult r081 := by
  refine ⟨caps_13,?_⟩
  intro d hd htop
  change d ≤ 39 at htop
  interval_cases d
  · exact cert_81_2
  · exact cert_81_3
  · exact cert_81_4
  · exact cert_81_5
  · exact cert_81_6
  · exact cert_81_7
  · exact cert_81_8
  · exact cert_81_9
  · exact cert_81_10
  · exact cert_81_11
  · exact cert_81_12
  · exact cert_81_13
  · exact cert_81_14
  · exact cert_81_15
  · exact cert_81_16
  · exact cert_81_17
  · exact cert_81_18
  · exact cert_81_19
  · exact cert_81_20
  · exact cert_81_21
  · exact cert_81_22
  · exact cert_81_23
  · exact cert_81_24
  · exact cert_81_25
  · exact cert_81_26
  · exact cert_81_27
  · exact cert_81_28
  · exact cert_81_29
  · exact cert_81_30
  · exact cert_81_31
  · exact cert_81_32
  · exact cert_81_33
  · exact cert_81_34
  · exact cert_81_35
  · exact cert_81_36
  · exact cert_81_37
  · exact cert_81_38
  · exact cert_81_39


theorem cert_82_2 : coreCheck r082 2 = true := by decide +kernel
theorem cert_82_3 : coreCheck r082 3 = true := by decide +kernel
theorem cert_82_4 : coreCheck r082 4 = true := by decide +kernel
theorem cert_82_5 : coreCheck r082 5 = true := by decide +kernel
theorem cert_82_6 : coreCheck r082 6 = true := by decide +kernel
theorem cert_82_7 : coreCheck r082 7 = true := by decide +kernel
theorem cert_82_8 : coreCheck r082 8 = true := by decide +kernel
theorem cert_82_9 : coreCheck r082 9 = true := by decide +kernel
theorem cert_82_10 : coreCheck r082 10 = true := by decide +kernel
theorem cert_82_11 : coreCheck r082 11 = true := by decide +kernel
theorem cert_82_12 : coreCheck r082 12 = true := by decide +kernel
theorem cert_82_13 : coreCheck r082 13 = true := by decide +kernel
theorem cert_82_14 : coreCheck r082 14 = true := by decide +kernel
theorem cert_82_15 : coreCheck r082 15 = true := by decide +kernel
theorem cert_82_16 : coreCheck r082 16 = true := by decide +kernel
theorem cert_82_17 : coreCheck r082 17 = true := by decide +kernel
theorem cert_82_18 : coreCheck r082 18 = true := by decide +kernel
theorem cert_82_19 : coreCheck r082 19 = true := by decide +kernel
theorem cert_82_20 : coreCheck r082 20 = true := by decide +kernel
theorem cert_82_21 : coreCheck r082 21 = true := by decide +kernel
theorem cert_82_22 : coreCheck r082 22 = true := by decide +kernel
theorem cert_82_23 : coreCheck r082 23 = true := by decide +kernel
theorem cert_82_24 : coreCheck r082 24 = true := by decide +kernel
theorem cert_82_25 : coreCheck r082 25 = true := by decide +kernel
theorem cert_82_26 : coreCheck r082 26 = true := by decide +kernel
theorem cert_82_27 : coreCheck r082 27 = true := by decide +kernel
theorem cert_82_28 : coreCheck r082 28 = true := by decide +kernel
theorem cert_82_29 : coreCheck r082 29 = true := by decide +kernel
theorem cert_82_30 : coreCheck r082 30 = true := by decide +kernel
theorem cert_82_31 : coreCheck r082 31 = true := by decide +kernel
theorem cert_82_32 : coreCheck r082 32 = true := by decide +kernel
theorem cert_82_33 : coreCheck r082 33 = true := by decide +kernel
theorem cert_82_34 : coreCheck r082 34 = true := by decide +kernel
theorem cert_82_35 : coreCheck r082 35 = true := by decide +kernel
theorem cert_82_36 : coreCheck r082 36 = true := by decide +kernel
theorem cert_82_37 : coreCheck r082 37 = true := by decide +kernel
theorem cert_82_38 : coreCheck r082 38 = true := by decide +kernel
theorem cert_82_39 : coreCheck r082 39 = true := by decide +kernel
theorem result_82 : CoreResult r082 := by
  refine ⟨caps_13,?_⟩
  intro d hd htop
  change d ≤ 39 at htop
  interval_cases d
  · exact cert_82_2
  · exact cert_82_3
  · exact cert_82_4
  · exact cert_82_5
  · exact cert_82_6
  · exact cert_82_7
  · exact cert_82_8
  · exact cert_82_9
  · exact cert_82_10
  · exact cert_82_11
  · exact cert_82_12
  · exact cert_82_13
  · exact cert_82_14
  · exact cert_82_15
  · exact cert_82_16
  · exact cert_82_17
  · exact cert_82_18
  · exact cert_82_19
  · exact cert_82_20
  · exact cert_82_21
  · exact cert_82_22
  · exact cert_82_23
  · exact cert_82_24
  · exact cert_82_25
  · exact cert_82_26
  · exact cert_82_27
  · exact cert_82_28
  · exact cert_82_29
  · exact cert_82_30
  · exact cert_82_31
  · exact cert_82_32
  · exact cert_82_33
  · exact cert_82_34
  · exact cert_82_35
  · exact cert_82_36
  · exact cert_82_37
  · exact cert_82_38
  · exact cert_82_39


theorem cert_83_2 : coreCheck r083 2 = true := by decide +kernel
theorem cert_83_3 : coreCheck r083 3 = true := by decide +kernel
theorem cert_83_4 : coreCheck r083 4 = true := by decide +kernel
theorem cert_83_5 : coreCheck r083 5 = true := by decide +kernel
theorem cert_83_6 : coreCheck r083 6 = true := by decide +kernel
theorem cert_83_7 : coreCheck r083 7 = true := by decide +kernel
theorem cert_83_8 : coreCheck r083 8 = true := by decide +kernel
theorem cert_83_9 : coreCheck r083 9 = true := by decide +kernel
theorem cert_83_10 : coreCheck r083 10 = true := by decide +kernel
theorem cert_83_11 : coreCheck r083 11 = true := by decide +kernel
theorem cert_83_12 : coreCheck r083 12 = true := by decide +kernel
theorem cert_83_13 : coreCheck r083 13 = true := by decide +kernel
theorem cert_83_14 : coreCheck r083 14 = true := by decide +kernel
theorem cert_83_15 : coreCheck r083 15 = true := by decide +kernel
theorem cert_83_16 : coreCheck r083 16 = true := by decide +kernel
theorem cert_83_17 : coreCheck r083 17 = true := by decide +kernel
theorem cert_83_18 : coreCheck r083 18 = true := by decide +kernel
theorem cert_83_19 : coreCheck r083 19 = true := by decide +kernel
theorem cert_83_20 : coreCheck r083 20 = true := by decide +kernel
theorem cert_83_21 : coreCheck r083 21 = true := by decide +kernel
theorem cert_83_22 : coreCheck r083 22 = true := by decide +kernel
theorem cert_83_23 : coreCheck r083 23 = true := by decide +kernel
theorem cert_83_24 : coreCheck r083 24 = true := by decide +kernel
theorem cert_83_25 : coreCheck r083 25 = true := by decide +kernel
theorem cert_83_26 : coreCheck r083 26 = true := by decide +kernel
theorem cert_83_27 : coreCheck r083 27 = true := by decide +kernel
theorem cert_83_28 : coreCheck r083 28 = true := by decide +kernel
theorem cert_83_29 : coreCheck r083 29 = true := by decide +kernel
theorem cert_83_30 : coreCheck r083 30 = true := by decide +kernel
theorem cert_83_31 : coreCheck r083 31 = true := by decide +kernel
theorem cert_83_32 : coreCheck r083 32 = true := by decide +kernel
theorem cert_83_33 : coreCheck r083 33 = true := by decide +kernel
theorem cert_83_34 : coreCheck r083 34 = true := by decide +kernel
theorem cert_83_35 : coreCheck r083 35 = true := by decide +kernel
theorem cert_83_36 : coreCheck r083 36 = true := by decide +kernel
theorem cert_83_37 : coreCheck r083 37 = true := by decide +kernel
theorem cert_83_38 : coreCheck r083 38 = true := by decide +kernel
theorem cert_83_39 : coreCheck r083 39 = true := by decide +kernel
theorem result_83 : CoreResult r083 := by
  refine ⟨caps_13,?_⟩
  intro d hd htop
  change d ≤ 39 at htop
  interval_cases d
  · exact cert_83_2
  · exact cert_83_3
  · exact cert_83_4
  · exact cert_83_5
  · exact cert_83_6
  · exact cert_83_7
  · exact cert_83_8
  · exact cert_83_9
  · exact cert_83_10
  · exact cert_83_11
  · exact cert_83_12
  · exact cert_83_13
  · exact cert_83_14
  · exact cert_83_15
  · exact cert_83_16
  · exact cert_83_17
  · exact cert_83_18
  · exact cert_83_19
  · exact cert_83_20
  · exact cert_83_21
  · exact cert_83_22
  · exact cert_83_23
  · exact cert_83_24
  · exact cert_83_25
  · exact cert_83_26
  · exact cert_83_27
  · exact cert_83_28
  · exact cert_83_29
  · exact cert_83_30
  · exact cert_83_31
  · exact cert_83_32
  · exact cert_83_33
  · exact cert_83_34
  · exact cert_83_35
  · exact cert_83_36
  · exact cert_83_37
  · exact cert_83_38
  · exact cert_83_39


theorem cert_84_2 : coreCheck r084 2 = true := by decide +kernel
theorem cert_84_3 : coreCheck r084 3 = true := by decide +kernel
theorem cert_84_4 : coreCheck r084 4 = true := by decide +kernel
theorem cert_84_5 : coreCheck r084 5 = true := by decide +kernel
theorem cert_84_6 : coreCheck r084 6 = true := by decide +kernel
theorem cert_84_7 : coreCheck r084 7 = true := by decide +kernel
theorem cert_84_8 : coreCheck r084 8 = true := by decide +kernel
theorem cert_84_9 : coreCheck r084 9 = true := by decide +kernel
theorem cert_84_10 : coreCheck r084 10 = true := by decide +kernel
theorem cert_84_11 : coreCheck r084 11 = true := by decide +kernel
theorem cert_84_12 : coreCheck r084 12 = true := by decide +kernel
theorem cert_84_13 : coreCheck r084 13 = true := by decide +kernel
theorem cert_84_14 : coreCheck r084 14 = true := by decide +kernel
theorem cert_84_15 : coreCheck r084 15 = true := by decide +kernel
theorem cert_84_16 : coreCheck r084 16 = true := by decide +kernel
theorem cert_84_17 : coreCheck r084 17 = true := by decide +kernel
theorem cert_84_18 : coreCheck r084 18 = true := by decide +kernel
theorem cert_84_19 : coreCheck r084 19 = true := by decide +kernel
theorem cert_84_20 : coreCheck r084 20 = true := by decide +kernel
theorem cert_84_21 : coreCheck r084 21 = true := by decide +kernel
theorem cert_84_22 : coreCheck r084 22 = true := by decide +kernel
theorem cert_84_23 : coreCheck r084 23 = true := by decide +kernel
theorem cert_84_24 : coreCheck r084 24 = true := by decide +kernel
theorem cert_84_25 : coreCheck r084 25 = true := by decide +kernel
theorem cert_84_26 : coreCheck r084 26 = true := by decide +kernel
theorem cert_84_27 : coreCheck r084 27 = true := by decide +kernel
theorem cert_84_28 : coreCheck r084 28 = true := by decide +kernel
theorem cert_84_29 : coreCheck r084 29 = true := by decide +kernel
theorem cert_84_30 : coreCheck r084 30 = true := by decide +kernel
theorem cert_84_31 : coreCheck r084 31 = true := by decide +kernel
theorem cert_84_32 : coreCheck r084 32 = true := by decide +kernel
theorem cert_84_33 : coreCheck r084 33 = true := by decide +kernel
theorem cert_84_34 : coreCheck r084 34 = true := by decide +kernel
theorem cert_84_35 : coreCheck r084 35 = true := by decide +kernel
theorem cert_84_36 : coreCheck r084 36 = true := by decide +kernel
theorem cert_84_37 : coreCheck r084 37 = true := by decide +kernel
theorem cert_84_38 : coreCheck r084 38 = true := by decide +kernel
theorem cert_84_39 : coreCheck r084 39 = true := by decide +kernel
theorem result_84 : CoreResult r084 := by
  refine ⟨caps_13,?_⟩
  intro d hd htop
  change d ≤ 39 at htop
  interval_cases d
  · exact cert_84_2
  · exact cert_84_3
  · exact cert_84_4
  · exact cert_84_5
  · exact cert_84_6
  · exact cert_84_7
  · exact cert_84_8
  · exact cert_84_9
  · exact cert_84_10
  · exact cert_84_11
  · exact cert_84_12
  · exact cert_84_13
  · exact cert_84_14
  · exact cert_84_15
  · exact cert_84_16
  · exact cert_84_17
  · exact cert_84_18
  · exact cert_84_19
  · exact cert_84_20
  · exact cert_84_21
  · exact cert_84_22
  · exact cert_84_23
  · exact cert_84_24
  · exact cert_84_25
  · exact cert_84_26
  · exact cert_84_27
  · exact cert_84_28
  · exact cert_84_29
  · exact cert_84_30
  · exact cert_84_31
  · exact cert_84_32
  · exact cert_84_33
  · exact cert_84_34
  · exact cert_84_35
  · exact cert_84_36
  · exact cert_84_37
  · exact cert_84_38
  · exact cert_84_39

theorem results_g13 (i : ℕ) (hi : i < (recordsFor 13).size) : CoreResult (recordAt 13 i) := by
  change i < 8 at hi
  interval_cases i
  · exact result_77
  · exact result_78
  · exact result_79
  · exact result_80
  · exact result_81
  · exact result_82
  · exact result_83
  · exact result_84
end MO121687.FiniteGrid
