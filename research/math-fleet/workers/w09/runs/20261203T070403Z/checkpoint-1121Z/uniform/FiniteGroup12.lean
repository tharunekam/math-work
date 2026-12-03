import CoreResult
import Mathlib.Tactic.IntervalCases

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000


private theorem cap_12_2 : capCheck 12 2 9 7 = true := by decide +kernel
private theorem cap_12_3 : capCheck 12 3 9 7 = true := by decide +kernel
private theorem cap_12_4 : capCheck 12 4 9 7 = true := by decide +kernel
private theorem cap_12_5 : capCheck 12 5 9 7 = true := by decide +kernel
private theorem cap_12_6 : capCheck 12 6 9 7 = true := by decide +kernel
private theorem cap_12_7 : capCheck 12 7 9 7 = true := by decide +kernel
private theorem cap_12_8 : capCheck 12 8 9 7 = true := by decide +kernel
private theorem cap_12_9 : capCheck 12 9 9 7 = true := by decide +kernel
private theorem cap_12_10 : capCheck 12 10 9 7 = true := by decide +kernel
private theorem cap_12_11 : capCheck 12 11 9 7 = true := by decide +kernel
private theorem cap_12_12 : capCheck 12 12 9 7 = true := by decide +kernel
private theorem cap_12_13 : capCheck 12 13 9 7 = true := by decide +kernel
private theorem cap_12_14 : capCheck 12 14 9 7 = true := by decide +kernel
private theorem cap_12_15 : capCheck 12 15 9 7 = true := by decide +kernel
private theorem cap_12_16 : capCheck 12 16 9 7 = true := by decide +kernel
private theorem cap_12_17 : capCheck 12 17 9 7 = true := by decide +kernel
private theorem cap_12_18 : capCheck 12 18 9 7 = true := by decide +kernel
private theorem cap_12_19 : capCheck 12 19 9 7 = true := by decide +kernel
private theorem cap_12_20 : capCheck 12 20 9 7 = true := by decide +kernel
private theorem cap_12_21 : capCheck 12 21 9 7 = true := by decide +kernel
private theorem cap_12_22 : capCheck 12 22 9 7 = true := by decide +kernel
private theorem cap_12_23 : capCheck 12 23 9 7 = true := by decide +kernel
private theorem cap_12_24 : capCheck 12 24 9 7 = true := by decide +kernel
private theorem cap_12_25 : capCheck 12 25 9 7 = true := by decide +kernel
private theorem cap_12_26 : capCheck 12 26 9 7 = true := by decide +kernel
private theorem cap_12_27 : capCheck 12 27 9 7 = true := by decide +kernel
private theorem cap_12_28 : capCheck 12 28 9 7 = true := by decide +kernel
private theorem cap_12_29 : capCheck 12 29 9 7 = true := by decide +kernel
private theorem cap_12_30 : capCheck 12 30 9 7 = true := by decide +kernel
private theorem cap_12_31 : capCheck 12 31 9 7 = true := by decide +kernel
private theorem cap_12_32 : capCheck 12 32 9 7 = true := by decide +kernel
private theorem cap_12_33 : capCheck 12 33 9 7 = true := by decide +kernel
private theorem cap_12_34 : capCheck 12 34 9 7 = true := by decide +kernel
private theorem cap_12_35 : capCheck 12 35 9 7 = true := by decide +kernel
private theorem cap_12_36 : capCheck 12 36 9 7 = true := by decide +kernel
theorem caps_12 : CapOK 12 9 7 := by
  intro d hd htop
  change d ≤ 36 at htop
  interval_cases d
  · exact capCheck_sound cap_12_2
  · exact capCheck_sound cap_12_3
  · exact capCheck_sound cap_12_4
  · exact capCheck_sound cap_12_5
  · exact capCheck_sound cap_12_6
  · exact capCheck_sound cap_12_7
  · exact capCheck_sound cap_12_8
  · exact capCheck_sound cap_12_9
  · exact capCheck_sound cap_12_10
  · exact capCheck_sound cap_12_11
  · exact capCheck_sound cap_12_12
  · exact capCheck_sound cap_12_13
  · exact capCheck_sound cap_12_14
  · exact capCheck_sound cap_12_15
  · exact capCheck_sound cap_12_16
  · exact capCheck_sound cap_12_17
  · exact capCheck_sound cap_12_18
  · exact capCheck_sound cap_12_19
  · exact capCheck_sound cap_12_20
  · exact capCheck_sound cap_12_21
  · exact capCheck_sound cap_12_22
  · exact capCheck_sound cap_12_23
  · exact capCheck_sound cap_12_24
  · exact capCheck_sound cap_12_25
  · exact capCheck_sound cap_12_26
  · exact capCheck_sound cap_12_27
  · exact capCheck_sound cap_12_28
  · exact capCheck_sound cap_12_29
  · exact capCheck_sound cap_12_30
  · exact capCheck_sound cap_12_31
  · exact capCheck_sound cap_12_32
  · exact capCheck_sound cap_12_33
  · exact capCheck_sound cap_12_34
  · exact capCheck_sound cap_12_35
  · exact capCheck_sound cap_12_36


theorem cert_70_2 : coreCheck r070 2 = true := by decide +kernel
theorem cert_70_3 : coreCheck r070 3 = true := by decide +kernel
theorem cert_70_4 : coreCheck r070 4 = true := by decide +kernel
theorem cert_70_5 : coreCheck r070 5 = true := by decide +kernel
theorem cert_70_6 : coreCheck r070 6 = true := by decide +kernel
theorem cert_70_7 : coreCheck r070 7 = true := by decide +kernel
theorem cert_70_8 : coreCheck r070 8 = true := by decide +kernel
theorem cert_70_9 : coreCheck r070 9 = true := by decide +kernel
theorem cert_70_10 : coreCheck r070 10 = true := by decide +kernel
theorem cert_70_11 : coreCheck r070 11 = true := by decide +kernel
theorem cert_70_12 : coreCheck r070 12 = true := by decide +kernel
theorem cert_70_13 : coreCheck r070 13 = true := by decide +kernel
theorem cert_70_14 : coreCheck r070 14 = true := by decide +kernel
theorem cert_70_15 : coreCheck r070 15 = true := by decide +kernel
theorem cert_70_16 : coreCheck r070 16 = true := by decide +kernel
theorem cert_70_17 : coreCheck r070 17 = true := by decide +kernel
theorem cert_70_18 : coreCheck r070 18 = true := by decide +kernel
theorem cert_70_19 : coreCheck r070 19 = true := by decide +kernel
theorem cert_70_20 : coreCheck r070 20 = true := by decide +kernel
theorem cert_70_21 : coreCheck r070 21 = true := by decide +kernel
theorem cert_70_22 : coreCheck r070 22 = true := by decide +kernel
theorem cert_70_23 : coreCheck r070 23 = true := by decide +kernel
theorem cert_70_24 : coreCheck r070 24 = true := by decide +kernel
theorem cert_70_25 : coreCheck r070 25 = true := by decide +kernel
theorem cert_70_26 : coreCheck r070 26 = true := by decide +kernel
theorem cert_70_27 : coreCheck r070 27 = true := by decide +kernel
theorem cert_70_28 : coreCheck r070 28 = true := by decide +kernel
theorem cert_70_29 : coreCheck r070 29 = true := by decide +kernel
theorem cert_70_30 : coreCheck r070 30 = true := by decide +kernel
theorem cert_70_31 : coreCheck r070 31 = true := by decide +kernel
theorem cert_70_32 : coreCheck r070 32 = true := by decide +kernel
theorem cert_70_33 : coreCheck r070 33 = true := by decide +kernel
theorem cert_70_34 : coreCheck r070 34 = true := by decide +kernel
theorem cert_70_35 : coreCheck r070 35 = true := by decide +kernel
theorem cert_70_36 : coreCheck r070 36 = true := by decide +kernel
theorem result_70 : CoreResult r070 := by
  refine ⟨caps_12,?_⟩
  intro d hd htop
  change d ≤ 36 at htop
  interval_cases d
  · exact cert_70_2
  · exact cert_70_3
  · exact cert_70_4
  · exact cert_70_5
  · exact cert_70_6
  · exact cert_70_7
  · exact cert_70_8
  · exact cert_70_9
  · exact cert_70_10
  · exact cert_70_11
  · exact cert_70_12
  · exact cert_70_13
  · exact cert_70_14
  · exact cert_70_15
  · exact cert_70_16
  · exact cert_70_17
  · exact cert_70_18
  · exact cert_70_19
  · exact cert_70_20
  · exact cert_70_21
  · exact cert_70_22
  · exact cert_70_23
  · exact cert_70_24
  · exact cert_70_25
  · exact cert_70_26
  · exact cert_70_27
  · exact cert_70_28
  · exact cert_70_29
  · exact cert_70_30
  · exact cert_70_31
  · exact cert_70_32
  · exact cert_70_33
  · exact cert_70_34
  · exact cert_70_35
  · exact cert_70_36


theorem cert_71_2 : coreCheck r071 2 = true := by decide +kernel
theorem cert_71_3 : coreCheck r071 3 = true := by decide +kernel
theorem cert_71_4 : coreCheck r071 4 = true := by decide +kernel
theorem cert_71_5 : coreCheck r071 5 = true := by decide +kernel
theorem cert_71_6 : coreCheck r071 6 = true := by decide +kernel
theorem cert_71_7 : coreCheck r071 7 = true := by decide +kernel
theorem cert_71_8 : coreCheck r071 8 = true := by decide +kernel
theorem cert_71_9 : coreCheck r071 9 = true := by decide +kernel
theorem cert_71_10 : coreCheck r071 10 = true := by decide +kernel
theorem cert_71_11 : coreCheck r071 11 = true := by decide +kernel
theorem cert_71_12 : coreCheck r071 12 = true := by decide +kernel
theorem cert_71_13 : coreCheck r071 13 = true := by decide +kernel
theorem cert_71_14 : coreCheck r071 14 = true := by decide +kernel
theorem cert_71_15 : coreCheck r071 15 = true := by decide +kernel
theorem cert_71_16 : coreCheck r071 16 = true := by decide +kernel
theorem cert_71_17 : coreCheck r071 17 = true := by decide +kernel
theorem cert_71_18 : coreCheck r071 18 = true := by decide +kernel
theorem cert_71_19 : coreCheck r071 19 = true := by decide +kernel
theorem cert_71_20 : coreCheck r071 20 = true := by decide +kernel
theorem cert_71_21 : coreCheck r071 21 = true := by decide +kernel
theorem cert_71_22 : coreCheck r071 22 = true := by decide +kernel
theorem cert_71_23 : coreCheck r071 23 = true := by decide +kernel
theorem cert_71_24 : coreCheck r071 24 = true := by decide +kernel
theorem cert_71_25 : coreCheck r071 25 = true := by decide +kernel
theorem cert_71_26 : coreCheck r071 26 = true := by decide +kernel
theorem cert_71_27 : coreCheck r071 27 = true := by decide +kernel
theorem cert_71_28 : coreCheck r071 28 = true := by decide +kernel
theorem cert_71_29 : coreCheck r071 29 = true := by decide +kernel
theorem cert_71_30 : coreCheck r071 30 = true := by decide +kernel
theorem cert_71_31 : coreCheck r071 31 = true := by decide +kernel
theorem cert_71_32 : coreCheck r071 32 = true := by decide +kernel
theorem cert_71_33 : coreCheck r071 33 = true := by decide +kernel
theorem cert_71_34 : coreCheck r071 34 = true := by decide +kernel
theorem cert_71_35 : coreCheck r071 35 = true := by decide +kernel
theorem cert_71_36 : coreCheck r071 36 = true := by decide +kernel
theorem result_71 : CoreResult r071 := by
  refine ⟨caps_12,?_⟩
  intro d hd htop
  change d ≤ 36 at htop
  interval_cases d
  · exact cert_71_2
  · exact cert_71_3
  · exact cert_71_4
  · exact cert_71_5
  · exact cert_71_6
  · exact cert_71_7
  · exact cert_71_8
  · exact cert_71_9
  · exact cert_71_10
  · exact cert_71_11
  · exact cert_71_12
  · exact cert_71_13
  · exact cert_71_14
  · exact cert_71_15
  · exact cert_71_16
  · exact cert_71_17
  · exact cert_71_18
  · exact cert_71_19
  · exact cert_71_20
  · exact cert_71_21
  · exact cert_71_22
  · exact cert_71_23
  · exact cert_71_24
  · exact cert_71_25
  · exact cert_71_26
  · exact cert_71_27
  · exact cert_71_28
  · exact cert_71_29
  · exact cert_71_30
  · exact cert_71_31
  · exact cert_71_32
  · exact cert_71_33
  · exact cert_71_34
  · exact cert_71_35
  · exact cert_71_36


theorem cert_72_2 : coreCheck r072 2 = true := by decide +kernel
theorem cert_72_3 : coreCheck r072 3 = true := by decide +kernel
theorem cert_72_4 : coreCheck r072 4 = true := by decide +kernel
theorem cert_72_5 : coreCheck r072 5 = true := by decide +kernel
theorem cert_72_6 : coreCheck r072 6 = true := by decide +kernel
theorem cert_72_7 : coreCheck r072 7 = true := by decide +kernel
theorem cert_72_8 : coreCheck r072 8 = true := by decide +kernel
theorem cert_72_9 : coreCheck r072 9 = true := by decide +kernel
theorem cert_72_10 : coreCheck r072 10 = true := by decide +kernel
theorem cert_72_11 : coreCheck r072 11 = true := by decide +kernel
theorem cert_72_12 : coreCheck r072 12 = true := by decide +kernel
theorem cert_72_13 : coreCheck r072 13 = true := by decide +kernel
theorem cert_72_14 : coreCheck r072 14 = true := by decide +kernel
theorem cert_72_15 : coreCheck r072 15 = true := by decide +kernel
theorem cert_72_16 : coreCheck r072 16 = true := by decide +kernel
theorem cert_72_17 : coreCheck r072 17 = true := by decide +kernel
theorem cert_72_18 : coreCheck r072 18 = true := by decide +kernel
theorem cert_72_19 : coreCheck r072 19 = true := by decide +kernel
theorem cert_72_20 : coreCheck r072 20 = true := by decide +kernel
theorem cert_72_21 : coreCheck r072 21 = true := by decide +kernel
theorem cert_72_22 : coreCheck r072 22 = true := by decide +kernel
theorem cert_72_23 : coreCheck r072 23 = true := by decide +kernel
theorem cert_72_24 : coreCheck r072 24 = true := by decide +kernel
theorem cert_72_25 : coreCheck r072 25 = true := by decide +kernel
theorem cert_72_26 : coreCheck r072 26 = true := by decide +kernel
theorem cert_72_27 : coreCheck r072 27 = true := by decide +kernel
theorem cert_72_28 : coreCheck r072 28 = true := by decide +kernel
theorem cert_72_29 : coreCheck r072 29 = true := by decide +kernel
theorem cert_72_30 : coreCheck r072 30 = true := by decide +kernel
theorem cert_72_31 : coreCheck r072 31 = true := by decide +kernel
theorem cert_72_32 : coreCheck r072 32 = true := by decide +kernel
theorem cert_72_33 : coreCheck r072 33 = true := by decide +kernel
theorem cert_72_34 : coreCheck r072 34 = true := by decide +kernel
theorem cert_72_35 : coreCheck r072 35 = true := by decide +kernel
theorem cert_72_36 : coreCheck r072 36 = true := by decide +kernel
theorem result_72 : CoreResult r072 := by
  refine ⟨caps_12,?_⟩
  intro d hd htop
  change d ≤ 36 at htop
  interval_cases d
  · exact cert_72_2
  · exact cert_72_3
  · exact cert_72_4
  · exact cert_72_5
  · exact cert_72_6
  · exact cert_72_7
  · exact cert_72_8
  · exact cert_72_9
  · exact cert_72_10
  · exact cert_72_11
  · exact cert_72_12
  · exact cert_72_13
  · exact cert_72_14
  · exact cert_72_15
  · exact cert_72_16
  · exact cert_72_17
  · exact cert_72_18
  · exact cert_72_19
  · exact cert_72_20
  · exact cert_72_21
  · exact cert_72_22
  · exact cert_72_23
  · exact cert_72_24
  · exact cert_72_25
  · exact cert_72_26
  · exact cert_72_27
  · exact cert_72_28
  · exact cert_72_29
  · exact cert_72_30
  · exact cert_72_31
  · exact cert_72_32
  · exact cert_72_33
  · exact cert_72_34
  · exact cert_72_35
  · exact cert_72_36


theorem cert_73_2 : coreCheck r073 2 = true := by decide +kernel
theorem cert_73_3 : coreCheck r073 3 = true := by decide +kernel
theorem cert_73_4 : coreCheck r073 4 = true := by decide +kernel
theorem cert_73_5 : coreCheck r073 5 = true := by decide +kernel
theorem cert_73_6 : coreCheck r073 6 = true := by decide +kernel
theorem cert_73_7 : coreCheck r073 7 = true := by decide +kernel
theorem cert_73_8 : coreCheck r073 8 = true := by decide +kernel
theorem cert_73_9 : coreCheck r073 9 = true := by decide +kernel
theorem cert_73_10 : coreCheck r073 10 = true := by decide +kernel
theorem cert_73_11 : coreCheck r073 11 = true := by decide +kernel
theorem cert_73_12 : coreCheck r073 12 = true := by decide +kernel
theorem cert_73_13 : coreCheck r073 13 = true := by decide +kernel
theorem cert_73_14 : coreCheck r073 14 = true := by decide +kernel
theorem cert_73_15 : coreCheck r073 15 = true := by decide +kernel
theorem cert_73_16 : coreCheck r073 16 = true := by decide +kernel
theorem cert_73_17 : coreCheck r073 17 = true := by decide +kernel
theorem cert_73_18 : coreCheck r073 18 = true := by decide +kernel
theorem cert_73_19 : coreCheck r073 19 = true := by decide +kernel
theorem cert_73_20 : coreCheck r073 20 = true := by decide +kernel
theorem cert_73_21 : coreCheck r073 21 = true := by decide +kernel
theorem cert_73_22 : coreCheck r073 22 = true := by decide +kernel
theorem cert_73_23 : coreCheck r073 23 = true := by decide +kernel
theorem cert_73_24 : coreCheck r073 24 = true := by decide +kernel
theorem cert_73_25 : coreCheck r073 25 = true := by decide +kernel
theorem cert_73_26 : coreCheck r073 26 = true := by decide +kernel
theorem cert_73_27 : coreCheck r073 27 = true := by decide +kernel
theorem cert_73_28 : coreCheck r073 28 = true := by decide +kernel
theorem cert_73_29 : coreCheck r073 29 = true := by decide +kernel
theorem cert_73_30 : coreCheck r073 30 = true := by decide +kernel
theorem cert_73_31 : coreCheck r073 31 = true := by decide +kernel
theorem cert_73_32 : coreCheck r073 32 = true := by decide +kernel
theorem cert_73_33 : coreCheck r073 33 = true := by decide +kernel
theorem cert_73_34 : coreCheck r073 34 = true := by decide +kernel
theorem cert_73_35 : coreCheck r073 35 = true := by decide +kernel
theorem cert_73_36 : coreCheck r073 36 = true := by decide +kernel
theorem result_73 : CoreResult r073 := by
  refine ⟨caps_12,?_⟩
  intro d hd htop
  change d ≤ 36 at htop
  interval_cases d
  · exact cert_73_2
  · exact cert_73_3
  · exact cert_73_4
  · exact cert_73_5
  · exact cert_73_6
  · exact cert_73_7
  · exact cert_73_8
  · exact cert_73_9
  · exact cert_73_10
  · exact cert_73_11
  · exact cert_73_12
  · exact cert_73_13
  · exact cert_73_14
  · exact cert_73_15
  · exact cert_73_16
  · exact cert_73_17
  · exact cert_73_18
  · exact cert_73_19
  · exact cert_73_20
  · exact cert_73_21
  · exact cert_73_22
  · exact cert_73_23
  · exact cert_73_24
  · exact cert_73_25
  · exact cert_73_26
  · exact cert_73_27
  · exact cert_73_28
  · exact cert_73_29
  · exact cert_73_30
  · exact cert_73_31
  · exact cert_73_32
  · exact cert_73_33
  · exact cert_73_34
  · exact cert_73_35
  · exact cert_73_36


theorem cert_74_2 : coreCheck r074 2 = true := by decide +kernel
theorem cert_74_3 : coreCheck r074 3 = true := by decide +kernel
theorem cert_74_4 : coreCheck r074 4 = true := by decide +kernel
theorem cert_74_5 : coreCheck r074 5 = true := by decide +kernel
theorem cert_74_6 : coreCheck r074 6 = true := by decide +kernel
theorem cert_74_7 : coreCheck r074 7 = true := by decide +kernel
theorem cert_74_8 : coreCheck r074 8 = true := by decide +kernel
theorem cert_74_9 : coreCheck r074 9 = true := by decide +kernel
theorem cert_74_10 : coreCheck r074 10 = true := by decide +kernel
theorem cert_74_11 : coreCheck r074 11 = true := by decide +kernel
theorem cert_74_12 : coreCheck r074 12 = true := by decide +kernel
theorem cert_74_13 : coreCheck r074 13 = true := by decide +kernel
theorem cert_74_14 : coreCheck r074 14 = true := by decide +kernel
theorem cert_74_15 : coreCheck r074 15 = true := by decide +kernel
theorem cert_74_16 : coreCheck r074 16 = true := by decide +kernel
theorem cert_74_17 : coreCheck r074 17 = true := by decide +kernel
theorem cert_74_18 : coreCheck r074 18 = true := by decide +kernel
theorem cert_74_19 : coreCheck r074 19 = true := by decide +kernel
theorem cert_74_20 : coreCheck r074 20 = true := by decide +kernel
theorem cert_74_21 : coreCheck r074 21 = true := by decide +kernel
theorem cert_74_22 : coreCheck r074 22 = true := by decide +kernel
theorem cert_74_23 : coreCheck r074 23 = true := by decide +kernel
theorem cert_74_24 : coreCheck r074 24 = true := by decide +kernel
theorem cert_74_25 : coreCheck r074 25 = true := by decide +kernel
theorem cert_74_26 : coreCheck r074 26 = true := by decide +kernel
theorem cert_74_27 : coreCheck r074 27 = true := by decide +kernel
theorem cert_74_28 : coreCheck r074 28 = true := by decide +kernel
theorem cert_74_29 : coreCheck r074 29 = true := by decide +kernel
theorem cert_74_30 : coreCheck r074 30 = true := by decide +kernel
theorem cert_74_31 : coreCheck r074 31 = true := by decide +kernel
theorem cert_74_32 : coreCheck r074 32 = true := by decide +kernel
theorem cert_74_33 : coreCheck r074 33 = true := by decide +kernel
theorem cert_74_34 : coreCheck r074 34 = true := by decide +kernel
theorem cert_74_35 : coreCheck r074 35 = true := by decide +kernel
theorem cert_74_36 : coreCheck r074 36 = true := by decide +kernel
theorem result_74 : CoreResult r074 := by
  refine ⟨caps_12,?_⟩
  intro d hd htop
  change d ≤ 36 at htop
  interval_cases d
  · exact cert_74_2
  · exact cert_74_3
  · exact cert_74_4
  · exact cert_74_5
  · exact cert_74_6
  · exact cert_74_7
  · exact cert_74_8
  · exact cert_74_9
  · exact cert_74_10
  · exact cert_74_11
  · exact cert_74_12
  · exact cert_74_13
  · exact cert_74_14
  · exact cert_74_15
  · exact cert_74_16
  · exact cert_74_17
  · exact cert_74_18
  · exact cert_74_19
  · exact cert_74_20
  · exact cert_74_21
  · exact cert_74_22
  · exact cert_74_23
  · exact cert_74_24
  · exact cert_74_25
  · exact cert_74_26
  · exact cert_74_27
  · exact cert_74_28
  · exact cert_74_29
  · exact cert_74_30
  · exact cert_74_31
  · exact cert_74_32
  · exact cert_74_33
  · exact cert_74_34
  · exact cert_74_35
  · exact cert_74_36


theorem cert_75_2 : coreCheck r075 2 = true := by decide +kernel
theorem cert_75_3 : coreCheck r075 3 = true := by decide +kernel
theorem cert_75_4 : coreCheck r075 4 = true := by decide +kernel
theorem cert_75_5 : coreCheck r075 5 = true := by decide +kernel
theorem cert_75_6 : coreCheck r075 6 = true := by decide +kernel
theorem cert_75_7 : coreCheck r075 7 = true := by decide +kernel
theorem cert_75_8 : coreCheck r075 8 = true := by decide +kernel
theorem cert_75_9 : coreCheck r075 9 = true := by decide +kernel
theorem cert_75_10 : coreCheck r075 10 = true := by decide +kernel
theorem cert_75_11 : coreCheck r075 11 = true := by decide +kernel
theorem cert_75_12 : coreCheck r075 12 = true := by decide +kernel
theorem cert_75_13 : coreCheck r075 13 = true := by decide +kernel
theorem cert_75_14 : coreCheck r075 14 = true := by decide +kernel
theorem cert_75_15 : coreCheck r075 15 = true := by decide +kernel
theorem cert_75_16 : coreCheck r075 16 = true := by decide +kernel
theorem cert_75_17 : coreCheck r075 17 = true := by decide +kernel
theorem cert_75_18 : coreCheck r075 18 = true := by decide +kernel
theorem cert_75_19 : coreCheck r075 19 = true := by decide +kernel
theorem cert_75_20 : coreCheck r075 20 = true := by decide +kernel
theorem cert_75_21 : coreCheck r075 21 = true := by decide +kernel
theorem cert_75_22 : coreCheck r075 22 = true := by decide +kernel
theorem cert_75_23 : coreCheck r075 23 = true := by decide +kernel
theorem cert_75_24 : coreCheck r075 24 = true := by decide +kernel
theorem cert_75_25 : coreCheck r075 25 = true := by decide +kernel
theorem cert_75_26 : coreCheck r075 26 = true := by decide +kernel
theorem cert_75_27 : coreCheck r075 27 = true := by decide +kernel
theorem cert_75_28 : coreCheck r075 28 = true := by decide +kernel
theorem cert_75_29 : coreCheck r075 29 = true := by decide +kernel
theorem cert_75_30 : coreCheck r075 30 = true := by decide +kernel
theorem cert_75_31 : coreCheck r075 31 = true := by decide +kernel
theorem cert_75_32 : coreCheck r075 32 = true := by decide +kernel
theorem cert_75_33 : coreCheck r075 33 = true := by decide +kernel
theorem cert_75_34 : coreCheck r075 34 = true := by decide +kernel
theorem cert_75_35 : coreCheck r075 35 = true := by decide +kernel
theorem cert_75_36 : coreCheck r075 36 = true := by decide +kernel
theorem result_75 : CoreResult r075 := by
  refine ⟨caps_12,?_⟩
  intro d hd htop
  change d ≤ 36 at htop
  interval_cases d
  · exact cert_75_2
  · exact cert_75_3
  · exact cert_75_4
  · exact cert_75_5
  · exact cert_75_6
  · exact cert_75_7
  · exact cert_75_8
  · exact cert_75_9
  · exact cert_75_10
  · exact cert_75_11
  · exact cert_75_12
  · exact cert_75_13
  · exact cert_75_14
  · exact cert_75_15
  · exact cert_75_16
  · exact cert_75_17
  · exact cert_75_18
  · exact cert_75_19
  · exact cert_75_20
  · exact cert_75_21
  · exact cert_75_22
  · exact cert_75_23
  · exact cert_75_24
  · exact cert_75_25
  · exact cert_75_26
  · exact cert_75_27
  · exact cert_75_28
  · exact cert_75_29
  · exact cert_75_30
  · exact cert_75_31
  · exact cert_75_32
  · exact cert_75_33
  · exact cert_75_34
  · exact cert_75_35
  · exact cert_75_36


theorem cert_76_2 : coreCheck r076 2 = true := by decide +kernel
theorem cert_76_3 : coreCheck r076 3 = true := by decide +kernel
theorem cert_76_4 : coreCheck r076 4 = true := by decide +kernel
theorem cert_76_5 : coreCheck r076 5 = true := by decide +kernel
theorem cert_76_6 : coreCheck r076 6 = true := by decide +kernel
theorem cert_76_7 : coreCheck r076 7 = true := by decide +kernel
theorem cert_76_8 : coreCheck r076 8 = true := by decide +kernel
theorem cert_76_9 : coreCheck r076 9 = true := by decide +kernel
theorem cert_76_10 : coreCheck r076 10 = true := by decide +kernel
theorem cert_76_11 : coreCheck r076 11 = true := by decide +kernel
theorem cert_76_12 : coreCheck r076 12 = true := by decide +kernel
theorem cert_76_13 : coreCheck r076 13 = true := by decide +kernel
theorem cert_76_14 : coreCheck r076 14 = true := by decide +kernel
theorem cert_76_15 : coreCheck r076 15 = true := by decide +kernel
theorem cert_76_16 : coreCheck r076 16 = true := by decide +kernel
theorem cert_76_17 : coreCheck r076 17 = true := by decide +kernel
theorem cert_76_18 : coreCheck r076 18 = true := by decide +kernel
theorem cert_76_19 : coreCheck r076 19 = true := by decide +kernel
theorem cert_76_20 : coreCheck r076 20 = true := by decide +kernel
theorem cert_76_21 : coreCheck r076 21 = true := by decide +kernel
theorem cert_76_22 : coreCheck r076 22 = true := by decide +kernel
theorem cert_76_23 : coreCheck r076 23 = true := by decide +kernel
theorem cert_76_24 : coreCheck r076 24 = true := by decide +kernel
theorem cert_76_25 : coreCheck r076 25 = true := by decide +kernel
theorem cert_76_26 : coreCheck r076 26 = true := by decide +kernel
theorem cert_76_27 : coreCheck r076 27 = true := by decide +kernel
theorem cert_76_28 : coreCheck r076 28 = true := by decide +kernel
theorem cert_76_29 : coreCheck r076 29 = true := by decide +kernel
theorem cert_76_30 : coreCheck r076 30 = true := by decide +kernel
theorem cert_76_31 : coreCheck r076 31 = true := by decide +kernel
theorem cert_76_32 : coreCheck r076 32 = true := by decide +kernel
theorem cert_76_33 : coreCheck r076 33 = true := by decide +kernel
theorem cert_76_34 : coreCheck r076 34 = true := by decide +kernel
theorem cert_76_35 : coreCheck r076 35 = true := by decide +kernel
theorem cert_76_36 : coreCheck r076 36 = true := by decide +kernel
theorem result_76 : CoreResult r076 := by
  refine ⟨caps_12,?_⟩
  intro d hd htop
  change d ≤ 36 at htop
  interval_cases d
  · exact cert_76_2
  · exact cert_76_3
  · exact cert_76_4
  · exact cert_76_5
  · exact cert_76_6
  · exact cert_76_7
  · exact cert_76_8
  · exact cert_76_9
  · exact cert_76_10
  · exact cert_76_11
  · exact cert_76_12
  · exact cert_76_13
  · exact cert_76_14
  · exact cert_76_15
  · exact cert_76_16
  · exact cert_76_17
  · exact cert_76_18
  · exact cert_76_19
  · exact cert_76_20
  · exact cert_76_21
  · exact cert_76_22
  · exact cert_76_23
  · exact cert_76_24
  · exact cert_76_25
  · exact cert_76_26
  · exact cert_76_27
  · exact cert_76_28
  · exact cert_76_29
  · exact cert_76_30
  · exact cert_76_31
  · exact cert_76_32
  · exact cert_76_33
  · exact cert_76_34
  · exact cert_76_35
  · exact cert_76_36

theorem results_g12 (i : ℕ) (hi : i < (recordsFor 12).size) : CoreResult (recordAt 12 i) := by
  change i < 7 at hi
  interval_cases i
  · exact result_70
  · exact result_71
  · exact result_72
  · exact result_73
  · exact result_74
  · exact result_75
  · exact result_76
end MO121687.FiniteGrid
