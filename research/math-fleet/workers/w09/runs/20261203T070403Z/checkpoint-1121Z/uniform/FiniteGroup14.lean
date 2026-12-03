import CoreResult
import Mathlib.Tactic.IntervalCases

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000


private theorem cap_14_2 : capCheck 14 2 11 8 = true := by decide +kernel
private theorem cap_14_3 : capCheck 14 3 11 8 = true := by decide +kernel
private theorem cap_14_4 : capCheck 14 4 11 8 = true := by decide +kernel
private theorem cap_14_5 : capCheck 14 5 11 8 = true := by decide +kernel
private theorem cap_14_6 : capCheck 14 6 11 8 = true := by decide +kernel
private theorem cap_14_7 : capCheck 14 7 11 8 = true := by decide +kernel
private theorem cap_14_8 : capCheck 14 8 11 8 = true := by decide +kernel
private theorem cap_14_9 : capCheck 14 9 11 8 = true := by decide +kernel
private theorem cap_14_10 : capCheck 14 10 11 8 = true := by decide +kernel
private theorem cap_14_11 : capCheck 14 11 11 8 = true := by decide +kernel
private theorem cap_14_12 : capCheck 14 12 11 8 = true := by decide +kernel
private theorem cap_14_13 : capCheck 14 13 11 8 = true := by decide +kernel
private theorem cap_14_14 : capCheck 14 14 11 8 = true := by decide +kernel
private theorem cap_14_15 : capCheck 14 15 11 8 = true := by decide +kernel
private theorem cap_14_16 : capCheck 14 16 11 8 = true := by decide +kernel
private theorem cap_14_17 : capCheck 14 17 11 8 = true := by decide +kernel
private theorem cap_14_18 : capCheck 14 18 11 8 = true := by decide +kernel
private theorem cap_14_19 : capCheck 14 19 11 8 = true := by decide +kernel
private theorem cap_14_20 : capCheck 14 20 11 8 = true := by decide +kernel
private theorem cap_14_21 : capCheck 14 21 11 8 = true := by decide +kernel
private theorem cap_14_22 : capCheck 14 22 11 8 = true := by decide +kernel
private theorem cap_14_23 : capCheck 14 23 11 8 = true := by decide +kernel
private theorem cap_14_24 : capCheck 14 24 11 8 = true := by decide +kernel
private theorem cap_14_25 : capCheck 14 25 11 8 = true := by decide +kernel
private theorem cap_14_26 : capCheck 14 26 11 8 = true := by decide +kernel
private theorem cap_14_27 : capCheck 14 27 11 8 = true := by decide +kernel
private theorem cap_14_28 : capCheck 14 28 11 8 = true := by decide +kernel
private theorem cap_14_29 : capCheck 14 29 11 8 = true := by decide +kernel
private theorem cap_14_30 : capCheck 14 30 11 8 = true := by decide +kernel
private theorem cap_14_31 : capCheck 14 31 11 8 = true := by decide +kernel
private theorem cap_14_32 : capCheck 14 32 11 8 = true := by decide +kernel
private theorem cap_14_33 : capCheck 14 33 11 8 = true := by decide +kernel
private theorem cap_14_34 : capCheck 14 34 11 8 = true := by decide +kernel
private theorem cap_14_35 : capCheck 14 35 11 8 = true := by decide +kernel
private theorem cap_14_36 : capCheck 14 36 11 8 = true := by decide +kernel
private theorem cap_14_37 : capCheck 14 37 11 8 = true := by decide +kernel
private theorem cap_14_38 : capCheck 14 38 11 8 = true := by decide +kernel
private theorem cap_14_39 : capCheck 14 39 11 8 = true := by decide +kernel
private theorem cap_14_40 : capCheck 14 40 11 8 = true := by decide +kernel
private theorem cap_14_41 : capCheck 14 41 11 8 = true := by decide +kernel
private theorem cap_14_42 : capCheck 14 42 11 8 = true := by decide +kernel
theorem caps_14 : CapOK 14 11 8 := by
  intro d hd htop
  change d ≤ 42 at htop
  interval_cases d
  · exact capCheck_sound cap_14_2
  · exact capCheck_sound cap_14_3
  · exact capCheck_sound cap_14_4
  · exact capCheck_sound cap_14_5
  · exact capCheck_sound cap_14_6
  · exact capCheck_sound cap_14_7
  · exact capCheck_sound cap_14_8
  · exact capCheck_sound cap_14_9
  · exact capCheck_sound cap_14_10
  · exact capCheck_sound cap_14_11
  · exact capCheck_sound cap_14_12
  · exact capCheck_sound cap_14_13
  · exact capCheck_sound cap_14_14
  · exact capCheck_sound cap_14_15
  · exact capCheck_sound cap_14_16
  · exact capCheck_sound cap_14_17
  · exact capCheck_sound cap_14_18
  · exact capCheck_sound cap_14_19
  · exact capCheck_sound cap_14_20
  · exact capCheck_sound cap_14_21
  · exact capCheck_sound cap_14_22
  · exact capCheck_sound cap_14_23
  · exact capCheck_sound cap_14_24
  · exact capCheck_sound cap_14_25
  · exact capCheck_sound cap_14_26
  · exact capCheck_sound cap_14_27
  · exact capCheck_sound cap_14_28
  · exact capCheck_sound cap_14_29
  · exact capCheck_sound cap_14_30
  · exact capCheck_sound cap_14_31
  · exact capCheck_sound cap_14_32
  · exact capCheck_sound cap_14_33
  · exact capCheck_sound cap_14_34
  · exact capCheck_sound cap_14_35
  · exact capCheck_sound cap_14_36
  · exact capCheck_sound cap_14_37
  · exact capCheck_sound cap_14_38
  · exact capCheck_sound cap_14_39
  · exact capCheck_sound cap_14_40
  · exact capCheck_sound cap_14_41
  · exact capCheck_sound cap_14_42


theorem cert_85_2 : coreCheck r085 2 = true := by decide +kernel
theorem cert_85_3 : coreCheck r085 3 = true := by decide +kernel
theorem cert_85_4 : coreCheck r085 4 = true := by decide +kernel
theorem cert_85_5 : coreCheck r085 5 = true := by decide +kernel
theorem cert_85_6 : coreCheck r085 6 = true := by decide +kernel
theorem cert_85_7 : coreCheck r085 7 = true := by decide +kernel
theorem cert_85_8 : coreCheck r085 8 = true := by decide +kernel
theorem cert_85_9 : coreCheck r085 9 = true := by decide +kernel
theorem cert_85_10 : coreCheck r085 10 = true := by decide +kernel
theorem cert_85_11 : coreCheck r085 11 = true := by decide +kernel
theorem cert_85_12 : coreCheck r085 12 = true := by decide +kernel
theorem cert_85_13 : coreCheck r085 13 = true := by decide +kernel
theorem cert_85_14 : coreCheck r085 14 = true := by decide +kernel
theorem cert_85_15 : coreCheck r085 15 = true := by decide +kernel
theorem cert_85_16 : coreCheck r085 16 = true := by decide +kernel
theorem cert_85_17 : coreCheck r085 17 = true := by decide +kernel
theorem cert_85_18 : coreCheck r085 18 = true := by decide +kernel
theorem cert_85_19 : coreCheck r085 19 = true := by decide +kernel
theorem cert_85_20 : coreCheck r085 20 = true := by decide +kernel
theorem cert_85_21 : coreCheck r085 21 = true := by decide +kernel
theorem cert_85_22 : coreCheck r085 22 = true := by decide +kernel
theorem cert_85_23 : coreCheck r085 23 = true := by decide +kernel
theorem cert_85_24 : coreCheck r085 24 = true := by decide +kernel
theorem cert_85_25 : coreCheck r085 25 = true := by decide +kernel
theorem cert_85_26 : coreCheck r085 26 = true := by decide +kernel
theorem cert_85_27 : coreCheck r085 27 = true := by decide +kernel
theorem cert_85_28 : coreCheck r085 28 = true := by decide +kernel
theorem cert_85_29 : coreCheck r085 29 = true := by decide +kernel
theorem cert_85_30 : coreCheck r085 30 = true := by decide +kernel
theorem cert_85_31 : coreCheck r085 31 = true := by decide +kernel
theorem cert_85_32 : coreCheck r085 32 = true := by decide +kernel
theorem cert_85_33 : coreCheck r085 33 = true := by decide +kernel
theorem cert_85_34 : coreCheck r085 34 = true := by decide +kernel
theorem cert_85_35 : coreCheck r085 35 = true := by decide +kernel
theorem cert_85_36 : coreCheck r085 36 = true := by decide +kernel
theorem cert_85_37 : coreCheck r085 37 = true := by decide +kernel
theorem cert_85_38 : coreCheck r085 38 = true := by decide +kernel
theorem cert_85_39 : coreCheck r085 39 = true := by decide +kernel
theorem cert_85_40 : coreCheck r085 40 = true := by decide +kernel
theorem cert_85_41 : coreCheck r085 41 = true := by decide +kernel
theorem cert_85_42 : coreCheck r085 42 = true := by decide +kernel
theorem result_85 : CoreResult r085 := by
  refine ⟨caps_14,?_⟩
  intro d hd htop
  change d ≤ 42 at htop
  interval_cases d
  · exact cert_85_2
  · exact cert_85_3
  · exact cert_85_4
  · exact cert_85_5
  · exact cert_85_6
  · exact cert_85_7
  · exact cert_85_8
  · exact cert_85_9
  · exact cert_85_10
  · exact cert_85_11
  · exact cert_85_12
  · exact cert_85_13
  · exact cert_85_14
  · exact cert_85_15
  · exact cert_85_16
  · exact cert_85_17
  · exact cert_85_18
  · exact cert_85_19
  · exact cert_85_20
  · exact cert_85_21
  · exact cert_85_22
  · exact cert_85_23
  · exact cert_85_24
  · exact cert_85_25
  · exact cert_85_26
  · exact cert_85_27
  · exact cert_85_28
  · exact cert_85_29
  · exact cert_85_30
  · exact cert_85_31
  · exact cert_85_32
  · exact cert_85_33
  · exact cert_85_34
  · exact cert_85_35
  · exact cert_85_36
  · exact cert_85_37
  · exact cert_85_38
  · exact cert_85_39
  · exact cert_85_40
  · exact cert_85_41
  · exact cert_85_42


theorem cert_86_2 : coreCheck r086 2 = true := by decide +kernel
theorem cert_86_3 : coreCheck r086 3 = true := by decide +kernel
theorem cert_86_4 : coreCheck r086 4 = true := by decide +kernel
theorem cert_86_5 : coreCheck r086 5 = true := by decide +kernel
theorem cert_86_6 : coreCheck r086 6 = true := by decide +kernel
theorem cert_86_7 : coreCheck r086 7 = true := by decide +kernel
theorem cert_86_8 : coreCheck r086 8 = true := by decide +kernel
theorem cert_86_9 : coreCheck r086 9 = true := by decide +kernel
theorem cert_86_10 : coreCheck r086 10 = true := by decide +kernel
theorem cert_86_11 : coreCheck r086 11 = true := by decide +kernel
theorem cert_86_12 : coreCheck r086 12 = true := by decide +kernel
theorem cert_86_13 : coreCheck r086 13 = true := by decide +kernel
theorem cert_86_14 : coreCheck r086 14 = true := by decide +kernel
theorem cert_86_15 : coreCheck r086 15 = true := by decide +kernel
theorem cert_86_16 : coreCheck r086 16 = true := by decide +kernel
theorem cert_86_17 : coreCheck r086 17 = true := by decide +kernel
theorem cert_86_18 : coreCheck r086 18 = true := by decide +kernel
theorem cert_86_19 : coreCheck r086 19 = true := by decide +kernel
theorem cert_86_20 : coreCheck r086 20 = true := by decide +kernel
theorem cert_86_21 : coreCheck r086 21 = true := by decide +kernel
theorem cert_86_22 : coreCheck r086 22 = true := by decide +kernel
theorem cert_86_23 : coreCheck r086 23 = true := by decide +kernel
theorem cert_86_24 : coreCheck r086 24 = true := by decide +kernel
theorem cert_86_25 : coreCheck r086 25 = true := by decide +kernel
theorem cert_86_26 : coreCheck r086 26 = true := by decide +kernel
theorem cert_86_27 : coreCheck r086 27 = true := by decide +kernel
theorem cert_86_28 : coreCheck r086 28 = true := by decide +kernel
theorem cert_86_29 : coreCheck r086 29 = true := by decide +kernel
theorem cert_86_30 : coreCheck r086 30 = true := by decide +kernel
theorem cert_86_31 : coreCheck r086 31 = true := by decide +kernel
theorem cert_86_32 : coreCheck r086 32 = true := by decide +kernel
theorem cert_86_33 : coreCheck r086 33 = true := by decide +kernel
theorem cert_86_34 : coreCheck r086 34 = true := by decide +kernel
theorem cert_86_35 : coreCheck r086 35 = true := by decide +kernel
theorem cert_86_36 : coreCheck r086 36 = true := by decide +kernel
theorem cert_86_37 : coreCheck r086 37 = true := by decide +kernel
theorem cert_86_38 : coreCheck r086 38 = true := by decide +kernel
theorem cert_86_39 : coreCheck r086 39 = true := by decide +kernel
theorem cert_86_40 : coreCheck r086 40 = true := by decide +kernel
theorem cert_86_41 : coreCheck r086 41 = true := by decide +kernel
theorem cert_86_42 : coreCheck r086 42 = true := by decide +kernel
theorem result_86 : CoreResult r086 := by
  refine ⟨caps_14,?_⟩
  intro d hd htop
  change d ≤ 42 at htop
  interval_cases d
  · exact cert_86_2
  · exact cert_86_3
  · exact cert_86_4
  · exact cert_86_5
  · exact cert_86_6
  · exact cert_86_7
  · exact cert_86_8
  · exact cert_86_9
  · exact cert_86_10
  · exact cert_86_11
  · exact cert_86_12
  · exact cert_86_13
  · exact cert_86_14
  · exact cert_86_15
  · exact cert_86_16
  · exact cert_86_17
  · exact cert_86_18
  · exact cert_86_19
  · exact cert_86_20
  · exact cert_86_21
  · exact cert_86_22
  · exact cert_86_23
  · exact cert_86_24
  · exact cert_86_25
  · exact cert_86_26
  · exact cert_86_27
  · exact cert_86_28
  · exact cert_86_29
  · exact cert_86_30
  · exact cert_86_31
  · exact cert_86_32
  · exact cert_86_33
  · exact cert_86_34
  · exact cert_86_35
  · exact cert_86_36
  · exact cert_86_37
  · exact cert_86_38
  · exact cert_86_39
  · exact cert_86_40
  · exact cert_86_41
  · exact cert_86_42


theorem cert_87_2 : coreCheck r087 2 = true := by decide +kernel
theorem cert_87_3 : coreCheck r087 3 = true := by decide +kernel
theorem cert_87_4 : coreCheck r087 4 = true := by decide +kernel
theorem cert_87_5 : coreCheck r087 5 = true := by decide +kernel
theorem cert_87_6 : coreCheck r087 6 = true := by decide +kernel
theorem cert_87_7 : coreCheck r087 7 = true := by decide +kernel
theorem cert_87_8 : coreCheck r087 8 = true := by decide +kernel
theorem cert_87_9 : coreCheck r087 9 = true := by decide +kernel
theorem cert_87_10 : coreCheck r087 10 = true := by decide +kernel
theorem cert_87_11 : coreCheck r087 11 = true := by decide +kernel
theorem cert_87_12 : coreCheck r087 12 = true := by decide +kernel
theorem cert_87_13 : coreCheck r087 13 = true := by decide +kernel
theorem cert_87_14 : coreCheck r087 14 = true := by decide +kernel
theorem cert_87_15 : coreCheck r087 15 = true := by decide +kernel
theorem cert_87_16 : coreCheck r087 16 = true := by decide +kernel
theorem cert_87_17 : coreCheck r087 17 = true := by decide +kernel
theorem cert_87_18 : coreCheck r087 18 = true := by decide +kernel
theorem cert_87_19 : coreCheck r087 19 = true := by decide +kernel
theorem cert_87_20 : coreCheck r087 20 = true := by decide +kernel
theorem cert_87_21 : coreCheck r087 21 = true := by decide +kernel
theorem cert_87_22 : coreCheck r087 22 = true := by decide +kernel
theorem cert_87_23 : coreCheck r087 23 = true := by decide +kernel
theorem cert_87_24 : coreCheck r087 24 = true := by decide +kernel
theorem cert_87_25 : coreCheck r087 25 = true := by decide +kernel
theorem cert_87_26 : coreCheck r087 26 = true := by decide +kernel
theorem cert_87_27 : coreCheck r087 27 = true := by decide +kernel
theorem cert_87_28 : coreCheck r087 28 = true := by decide +kernel
theorem cert_87_29 : coreCheck r087 29 = true := by decide +kernel
theorem cert_87_30 : coreCheck r087 30 = true := by decide +kernel
theorem cert_87_31 : coreCheck r087 31 = true := by decide +kernel
theorem cert_87_32 : coreCheck r087 32 = true := by decide +kernel
theorem cert_87_33 : coreCheck r087 33 = true := by decide +kernel
theorem cert_87_34 : coreCheck r087 34 = true := by decide +kernel
theorem cert_87_35 : coreCheck r087 35 = true := by decide +kernel
theorem cert_87_36 : coreCheck r087 36 = true := by decide +kernel
theorem cert_87_37 : coreCheck r087 37 = true := by decide +kernel
theorem cert_87_38 : coreCheck r087 38 = true := by decide +kernel
theorem cert_87_39 : coreCheck r087 39 = true := by decide +kernel
theorem cert_87_40 : coreCheck r087 40 = true := by decide +kernel
theorem cert_87_41 : coreCheck r087 41 = true := by decide +kernel
theorem cert_87_42 : coreCheck r087 42 = true := by decide +kernel
theorem result_87 : CoreResult r087 := by
  refine ⟨caps_14,?_⟩
  intro d hd htop
  change d ≤ 42 at htop
  interval_cases d
  · exact cert_87_2
  · exact cert_87_3
  · exact cert_87_4
  · exact cert_87_5
  · exact cert_87_6
  · exact cert_87_7
  · exact cert_87_8
  · exact cert_87_9
  · exact cert_87_10
  · exact cert_87_11
  · exact cert_87_12
  · exact cert_87_13
  · exact cert_87_14
  · exact cert_87_15
  · exact cert_87_16
  · exact cert_87_17
  · exact cert_87_18
  · exact cert_87_19
  · exact cert_87_20
  · exact cert_87_21
  · exact cert_87_22
  · exact cert_87_23
  · exact cert_87_24
  · exact cert_87_25
  · exact cert_87_26
  · exact cert_87_27
  · exact cert_87_28
  · exact cert_87_29
  · exact cert_87_30
  · exact cert_87_31
  · exact cert_87_32
  · exact cert_87_33
  · exact cert_87_34
  · exact cert_87_35
  · exact cert_87_36
  · exact cert_87_37
  · exact cert_87_38
  · exact cert_87_39
  · exact cert_87_40
  · exact cert_87_41
  · exact cert_87_42


theorem cert_88_2 : coreCheck r088 2 = true := by decide +kernel
theorem cert_88_3 : coreCheck r088 3 = true := by decide +kernel
theorem cert_88_4 : coreCheck r088 4 = true := by decide +kernel
theorem cert_88_5 : coreCheck r088 5 = true := by decide +kernel
theorem cert_88_6 : coreCheck r088 6 = true := by decide +kernel
theorem cert_88_7 : coreCheck r088 7 = true := by decide +kernel
theorem cert_88_8 : coreCheck r088 8 = true := by decide +kernel
theorem cert_88_9 : coreCheck r088 9 = true := by decide +kernel
theorem cert_88_10 : coreCheck r088 10 = true := by decide +kernel
theorem cert_88_11 : coreCheck r088 11 = true := by decide +kernel
theorem cert_88_12 : coreCheck r088 12 = true := by decide +kernel
theorem cert_88_13 : coreCheck r088 13 = true := by decide +kernel
theorem cert_88_14 : coreCheck r088 14 = true := by decide +kernel
theorem cert_88_15 : coreCheck r088 15 = true := by decide +kernel
theorem cert_88_16 : coreCheck r088 16 = true := by decide +kernel
theorem cert_88_17 : coreCheck r088 17 = true := by decide +kernel
theorem cert_88_18 : coreCheck r088 18 = true := by decide +kernel
theorem cert_88_19 : coreCheck r088 19 = true := by decide +kernel
theorem cert_88_20 : coreCheck r088 20 = true := by decide +kernel
theorem cert_88_21 : coreCheck r088 21 = true := by decide +kernel
theorem cert_88_22 : coreCheck r088 22 = true := by decide +kernel
theorem cert_88_23 : coreCheck r088 23 = true := by decide +kernel
theorem cert_88_24 : coreCheck r088 24 = true := by decide +kernel
theorem cert_88_25 : coreCheck r088 25 = true := by decide +kernel
theorem cert_88_26 : coreCheck r088 26 = true := by decide +kernel
theorem cert_88_27 : coreCheck r088 27 = true := by decide +kernel
theorem cert_88_28 : coreCheck r088 28 = true := by decide +kernel
theorem cert_88_29 : coreCheck r088 29 = true := by decide +kernel
theorem cert_88_30 : coreCheck r088 30 = true := by decide +kernel
theorem cert_88_31 : coreCheck r088 31 = true := by decide +kernel
theorem cert_88_32 : coreCheck r088 32 = true := by decide +kernel
theorem cert_88_33 : coreCheck r088 33 = true := by decide +kernel
theorem cert_88_34 : coreCheck r088 34 = true := by decide +kernel
theorem cert_88_35 : coreCheck r088 35 = true := by decide +kernel
theorem cert_88_36 : coreCheck r088 36 = true := by decide +kernel
theorem cert_88_37 : coreCheck r088 37 = true := by decide +kernel
theorem cert_88_38 : coreCheck r088 38 = true := by decide +kernel
theorem cert_88_39 : coreCheck r088 39 = true := by decide +kernel
theorem cert_88_40 : coreCheck r088 40 = true := by decide +kernel
theorem cert_88_41 : coreCheck r088 41 = true := by decide +kernel
theorem cert_88_42 : coreCheck r088 42 = true := by decide +kernel
theorem result_88 : CoreResult r088 := by
  refine ⟨caps_14,?_⟩
  intro d hd htop
  change d ≤ 42 at htop
  interval_cases d
  · exact cert_88_2
  · exact cert_88_3
  · exact cert_88_4
  · exact cert_88_5
  · exact cert_88_6
  · exact cert_88_7
  · exact cert_88_8
  · exact cert_88_9
  · exact cert_88_10
  · exact cert_88_11
  · exact cert_88_12
  · exact cert_88_13
  · exact cert_88_14
  · exact cert_88_15
  · exact cert_88_16
  · exact cert_88_17
  · exact cert_88_18
  · exact cert_88_19
  · exact cert_88_20
  · exact cert_88_21
  · exact cert_88_22
  · exact cert_88_23
  · exact cert_88_24
  · exact cert_88_25
  · exact cert_88_26
  · exact cert_88_27
  · exact cert_88_28
  · exact cert_88_29
  · exact cert_88_30
  · exact cert_88_31
  · exact cert_88_32
  · exact cert_88_33
  · exact cert_88_34
  · exact cert_88_35
  · exact cert_88_36
  · exact cert_88_37
  · exact cert_88_38
  · exact cert_88_39
  · exact cert_88_40
  · exact cert_88_41
  · exact cert_88_42


theorem cert_89_2 : coreCheck r089 2 = true := by decide +kernel
theorem cert_89_3 : coreCheck r089 3 = true := by decide +kernel
theorem cert_89_4 : coreCheck r089 4 = true := by decide +kernel
theorem cert_89_5 : coreCheck r089 5 = true := by decide +kernel
theorem cert_89_6 : coreCheck r089 6 = true := by decide +kernel
theorem cert_89_7 : coreCheck r089 7 = true := by decide +kernel
theorem cert_89_8 : coreCheck r089 8 = true := by decide +kernel
theorem cert_89_9 : coreCheck r089 9 = true := by decide +kernel
theorem cert_89_10 : coreCheck r089 10 = true := by decide +kernel
theorem cert_89_11 : coreCheck r089 11 = true := by decide +kernel
theorem cert_89_12 : coreCheck r089 12 = true := by decide +kernel
theorem cert_89_13 : coreCheck r089 13 = true := by decide +kernel
theorem cert_89_14 : coreCheck r089 14 = true := by decide +kernel
theorem cert_89_15 : coreCheck r089 15 = true := by decide +kernel
theorem cert_89_16 : coreCheck r089 16 = true := by decide +kernel
theorem cert_89_17 : coreCheck r089 17 = true := by decide +kernel
theorem cert_89_18 : coreCheck r089 18 = true := by decide +kernel
theorem cert_89_19 : coreCheck r089 19 = true := by decide +kernel
theorem cert_89_20 : coreCheck r089 20 = true := by decide +kernel
theorem cert_89_21 : coreCheck r089 21 = true := by decide +kernel
theorem cert_89_22 : coreCheck r089 22 = true := by decide +kernel
theorem cert_89_23 : coreCheck r089 23 = true := by decide +kernel
theorem cert_89_24 : coreCheck r089 24 = true := by decide +kernel
theorem cert_89_25 : coreCheck r089 25 = true := by decide +kernel
theorem cert_89_26 : coreCheck r089 26 = true := by decide +kernel
theorem cert_89_27 : coreCheck r089 27 = true := by decide +kernel
theorem cert_89_28 : coreCheck r089 28 = true := by decide +kernel
theorem cert_89_29 : coreCheck r089 29 = true := by decide +kernel
theorem cert_89_30 : coreCheck r089 30 = true := by decide +kernel
theorem cert_89_31 : coreCheck r089 31 = true := by decide +kernel
theorem cert_89_32 : coreCheck r089 32 = true := by decide +kernel
theorem cert_89_33 : coreCheck r089 33 = true := by decide +kernel
theorem cert_89_34 : coreCheck r089 34 = true := by decide +kernel
theorem cert_89_35 : coreCheck r089 35 = true := by decide +kernel
theorem cert_89_36 : coreCheck r089 36 = true := by decide +kernel
theorem cert_89_37 : coreCheck r089 37 = true := by decide +kernel
theorem cert_89_38 : coreCheck r089 38 = true := by decide +kernel
theorem cert_89_39 : coreCheck r089 39 = true := by decide +kernel
theorem cert_89_40 : coreCheck r089 40 = true := by decide +kernel
theorem cert_89_41 : coreCheck r089 41 = true := by decide +kernel
theorem cert_89_42 : coreCheck r089 42 = true := by decide +kernel
theorem result_89 : CoreResult r089 := by
  refine ⟨caps_14,?_⟩
  intro d hd htop
  change d ≤ 42 at htop
  interval_cases d
  · exact cert_89_2
  · exact cert_89_3
  · exact cert_89_4
  · exact cert_89_5
  · exact cert_89_6
  · exact cert_89_7
  · exact cert_89_8
  · exact cert_89_9
  · exact cert_89_10
  · exact cert_89_11
  · exact cert_89_12
  · exact cert_89_13
  · exact cert_89_14
  · exact cert_89_15
  · exact cert_89_16
  · exact cert_89_17
  · exact cert_89_18
  · exact cert_89_19
  · exact cert_89_20
  · exact cert_89_21
  · exact cert_89_22
  · exact cert_89_23
  · exact cert_89_24
  · exact cert_89_25
  · exact cert_89_26
  · exact cert_89_27
  · exact cert_89_28
  · exact cert_89_29
  · exact cert_89_30
  · exact cert_89_31
  · exact cert_89_32
  · exact cert_89_33
  · exact cert_89_34
  · exact cert_89_35
  · exact cert_89_36
  · exact cert_89_37
  · exact cert_89_38
  · exact cert_89_39
  · exact cert_89_40
  · exact cert_89_41
  · exact cert_89_42


theorem cert_90_2 : coreCheck r090 2 = true := by decide +kernel
theorem cert_90_3 : coreCheck r090 3 = true := by decide +kernel
theorem cert_90_4 : coreCheck r090 4 = true := by decide +kernel
theorem cert_90_5 : coreCheck r090 5 = true := by decide +kernel
theorem cert_90_6 : coreCheck r090 6 = true := by decide +kernel
theorem cert_90_7 : coreCheck r090 7 = true := by decide +kernel
theorem cert_90_8 : coreCheck r090 8 = true := by decide +kernel
theorem cert_90_9 : coreCheck r090 9 = true := by decide +kernel
theorem cert_90_10 : coreCheck r090 10 = true := by decide +kernel
theorem cert_90_11 : coreCheck r090 11 = true := by decide +kernel
theorem cert_90_12 : coreCheck r090 12 = true := by decide +kernel
theorem cert_90_13 : coreCheck r090 13 = true := by decide +kernel
theorem cert_90_14 : coreCheck r090 14 = true := by decide +kernel
theorem cert_90_15 : coreCheck r090 15 = true := by decide +kernel
theorem cert_90_16 : coreCheck r090 16 = true := by decide +kernel
theorem cert_90_17 : coreCheck r090 17 = true := by decide +kernel
theorem cert_90_18 : coreCheck r090 18 = true := by decide +kernel
theorem cert_90_19 : coreCheck r090 19 = true := by decide +kernel
theorem cert_90_20 : coreCheck r090 20 = true := by decide +kernel
theorem cert_90_21 : coreCheck r090 21 = true := by decide +kernel
theorem cert_90_22 : coreCheck r090 22 = true := by decide +kernel
theorem cert_90_23 : coreCheck r090 23 = true := by decide +kernel
theorem cert_90_24 : coreCheck r090 24 = true := by decide +kernel
theorem cert_90_25 : coreCheck r090 25 = true := by decide +kernel
theorem cert_90_26 : coreCheck r090 26 = true := by decide +kernel
theorem cert_90_27 : coreCheck r090 27 = true := by decide +kernel
theorem cert_90_28 : coreCheck r090 28 = true := by decide +kernel
theorem cert_90_29 : coreCheck r090 29 = true := by decide +kernel
theorem cert_90_30 : coreCheck r090 30 = true := by decide +kernel
theorem cert_90_31 : coreCheck r090 31 = true := by decide +kernel
theorem cert_90_32 : coreCheck r090 32 = true := by decide +kernel
theorem cert_90_33 : coreCheck r090 33 = true := by decide +kernel
theorem cert_90_34 : coreCheck r090 34 = true := by decide +kernel
theorem cert_90_35 : coreCheck r090 35 = true := by decide +kernel
theorem cert_90_36 : coreCheck r090 36 = true := by decide +kernel
theorem cert_90_37 : coreCheck r090 37 = true := by decide +kernel
theorem cert_90_38 : coreCheck r090 38 = true := by decide +kernel
theorem cert_90_39 : coreCheck r090 39 = true := by decide +kernel
theorem cert_90_40 : coreCheck r090 40 = true := by decide +kernel
theorem cert_90_41 : coreCheck r090 41 = true := by decide +kernel
theorem cert_90_42 : coreCheck r090 42 = true := by decide +kernel
theorem result_90 : CoreResult r090 := by
  refine ⟨caps_14,?_⟩
  intro d hd htop
  change d ≤ 42 at htop
  interval_cases d
  · exact cert_90_2
  · exact cert_90_3
  · exact cert_90_4
  · exact cert_90_5
  · exact cert_90_6
  · exact cert_90_7
  · exact cert_90_8
  · exact cert_90_9
  · exact cert_90_10
  · exact cert_90_11
  · exact cert_90_12
  · exact cert_90_13
  · exact cert_90_14
  · exact cert_90_15
  · exact cert_90_16
  · exact cert_90_17
  · exact cert_90_18
  · exact cert_90_19
  · exact cert_90_20
  · exact cert_90_21
  · exact cert_90_22
  · exact cert_90_23
  · exact cert_90_24
  · exact cert_90_25
  · exact cert_90_26
  · exact cert_90_27
  · exact cert_90_28
  · exact cert_90_29
  · exact cert_90_30
  · exact cert_90_31
  · exact cert_90_32
  · exact cert_90_33
  · exact cert_90_34
  · exact cert_90_35
  · exact cert_90_36
  · exact cert_90_37
  · exact cert_90_38
  · exact cert_90_39
  · exact cert_90_40
  · exact cert_90_41
  · exact cert_90_42


theorem cert_91_2 : coreCheck r091 2 = true := by decide +kernel
theorem cert_91_3 : coreCheck r091 3 = true := by decide +kernel
theorem cert_91_4 : coreCheck r091 4 = true := by decide +kernel
theorem cert_91_5 : coreCheck r091 5 = true := by decide +kernel
theorem cert_91_6 : coreCheck r091 6 = true := by decide +kernel
theorem cert_91_7 : coreCheck r091 7 = true := by decide +kernel
theorem cert_91_8 : coreCheck r091 8 = true := by decide +kernel
theorem cert_91_9 : coreCheck r091 9 = true := by decide +kernel
theorem cert_91_10 : coreCheck r091 10 = true := by decide +kernel
theorem cert_91_11 : coreCheck r091 11 = true := by decide +kernel
theorem cert_91_12 : coreCheck r091 12 = true := by decide +kernel
theorem cert_91_13 : coreCheck r091 13 = true := by decide +kernel
theorem cert_91_14 : coreCheck r091 14 = true := by decide +kernel
theorem cert_91_15 : coreCheck r091 15 = true := by decide +kernel
theorem cert_91_16 : coreCheck r091 16 = true := by decide +kernel
theorem cert_91_17 : coreCheck r091 17 = true := by decide +kernel
theorem cert_91_18 : coreCheck r091 18 = true := by decide +kernel
theorem cert_91_19 : coreCheck r091 19 = true := by decide +kernel
theorem cert_91_20 : coreCheck r091 20 = true := by decide +kernel
theorem cert_91_21 : coreCheck r091 21 = true := by decide +kernel
theorem cert_91_22 : coreCheck r091 22 = true := by decide +kernel
theorem cert_91_23 : coreCheck r091 23 = true := by decide +kernel
theorem cert_91_24 : coreCheck r091 24 = true := by decide +kernel
theorem cert_91_25 : coreCheck r091 25 = true := by decide +kernel
theorem cert_91_26 : coreCheck r091 26 = true := by decide +kernel
theorem cert_91_27 : coreCheck r091 27 = true := by decide +kernel
theorem cert_91_28 : coreCheck r091 28 = true := by decide +kernel
theorem cert_91_29 : coreCheck r091 29 = true := by decide +kernel
theorem cert_91_30 : coreCheck r091 30 = true := by decide +kernel
theorem cert_91_31 : coreCheck r091 31 = true := by decide +kernel
theorem cert_91_32 : coreCheck r091 32 = true := by decide +kernel
theorem cert_91_33 : coreCheck r091 33 = true := by decide +kernel
theorem cert_91_34 : coreCheck r091 34 = true := by decide +kernel
theorem cert_91_35 : coreCheck r091 35 = true := by decide +kernel
theorem cert_91_36 : coreCheck r091 36 = true := by decide +kernel
theorem cert_91_37 : coreCheck r091 37 = true := by decide +kernel
theorem cert_91_38 : coreCheck r091 38 = true := by decide +kernel
theorem cert_91_39 : coreCheck r091 39 = true := by decide +kernel
theorem cert_91_40 : coreCheck r091 40 = true := by decide +kernel
theorem cert_91_41 : coreCheck r091 41 = true := by decide +kernel
theorem cert_91_42 : coreCheck r091 42 = true := by decide +kernel
theorem result_91 : CoreResult r091 := by
  refine ⟨caps_14,?_⟩
  intro d hd htop
  change d ≤ 42 at htop
  interval_cases d
  · exact cert_91_2
  · exact cert_91_3
  · exact cert_91_4
  · exact cert_91_5
  · exact cert_91_6
  · exact cert_91_7
  · exact cert_91_8
  · exact cert_91_9
  · exact cert_91_10
  · exact cert_91_11
  · exact cert_91_12
  · exact cert_91_13
  · exact cert_91_14
  · exact cert_91_15
  · exact cert_91_16
  · exact cert_91_17
  · exact cert_91_18
  · exact cert_91_19
  · exact cert_91_20
  · exact cert_91_21
  · exact cert_91_22
  · exact cert_91_23
  · exact cert_91_24
  · exact cert_91_25
  · exact cert_91_26
  · exact cert_91_27
  · exact cert_91_28
  · exact cert_91_29
  · exact cert_91_30
  · exact cert_91_31
  · exact cert_91_32
  · exact cert_91_33
  · exact cert_91_34
  · exact cert_91_35
  · exact cert_91_36
  · exact cert_91_37
  · exact cert_91_38
  · exact cert_91_39
  · exact cert_91_40
  · exact cert_91_41
  · exact cert_91_42


theorem cert_92_2 : coreCheck r092 2 = true := by decide +kernel
theorem cert_92_3 : coreCheck r092 3 = true := by decide +kernel
theorem cert_92_4 : coreCheck r092 4 = true := by decide +kernel
theorem cert_92_5 : coreCheck r092 5 = true := by decide +kernel
theorem cert_92_6 : coreCheck r092 6 = true := by decide +kernel
theorem cert_92_7 : coreCheck r092 7 = true := by decide +kernel
theorem cert_92_8 : coreCheck r092 8 = true := by decide +kernel
theorem cert_92_9 : coreCheck r092 9 = true := by decide +kernel
theorem cert_92_10 : coreCheck r092 10 = true := by decide +kernel
theorem cert_92_11 : coreCheck r092 11 = true := by decide +kernel
theorem cert_92_12 : coreCheck r092 12 = true := by decide +kernel
theorem cert_92_13 : coreCheck r092 13 = true := by decide +kernel
theorem cert_92_14 : coreCheck r092 14 = true := by decide +kernel
theorem cert_92_15 : coreCheck r092 15 = true := by decide +kernel
theorem cert_92_16 : coreCheck r092 16 = true := by decide +kernel
theorem cert_92_17 : coreCheck r092 17 = true := by decide +kernel
theorem cert_92_18 : coreCheck r092 18 = true := by decide +kernel
theorem cert_92_19 : coreCheck r092 19 = true := by decide +kernel
theorem cert_92_20 : coreCheck r092 20 = true := by decide +kernel
theorem cert_92_21 : coreCheck r092 21 = true := by decide +kernel
theorem cert_92_22 : coreCheck r092 22 = true := by decide +kernel
theorem cert_92_23 : coreCheck r092 23 = true := by decide +kernel
theorem cert_92_24 : coreCheck r092 24 = true := by decide +kernel
theorem cert_92_25 : coreCheck r092 25 = true := by decide +kernel
theorem cert_92_26 : coreCheck r092 26 = true := by decide +kernel
theorem cert_92_27 : coreCheck r092 27 = true := by decide +kernel
theorem cert_92_28 : coreCheck r092 28 = true := by decide +kernel
theorem cert_92_29 : coreCheck r092 29 = true := by decide +kernel
theorem cert_92_30 : coreCheck r092 30 = true := by decide +kernel
theorem cert_92_31 : coreCheck r092 31 = true := by decide +kernel
theorem cert_92_32 : coreCheck r092 32 = true := by decide +kernel
theorem cert_92_33 : coreCheck r092 33 = true := by decide +kernel
theorem cert_92_34 : coreCheck r092 34 = true := by decide +kernel
theorem cert_92_35 : coreCheck r092 35 = true := by decide +kernel
theorem cert_92_36 : coreCheck r092 36 = true := by decide +kernel
theorem cert_92_37 : coreCheck r092 37 = true := by decide +kernel
theorem cert_92_38 : coreCheck r092 38 = true := by decide +kernel
theorem cert_92_39 : coreCheck r092 39 = true := by decide +kernel
theorem cert_92_40 : coreCheck r092 40 = true := by decide +kernel
theorem cert_92_41 : coreCheck r092 41 = true := by decide +kernel
theorem cert_92_42 : coreCheck r092 42 = true := by decide +kernel
theorem result_92 : CoreResult r092 := by
  refine ⟨caps_14,?_⟩
  intro d hd htop
  change d ≤ 42 at htop
  interval_cases d
  · exact cert_92_2
  · exact cert_92_3
  · exact cert_92_4
  · exact cert_92_5
  · exact cert_92_6
  · exact cert_92_7
  · exact cert_92_8
  · exact cert_92_9
  · exact cert_92_10
  · exact cert_92_11
  · exact cert_92_12
  · exact cert_92_13
  · exact cert_92_14
  · exact cert_92_15
  · exact cert_92_16
  · exact cert_92_17
  · exact cert_92_18
  · exact cert_92_19
  · exact cert_92_20
  · exact cert_92_21
  · exact cert_92_22
  · exact cert_92_23
  · exact cert_92_24
  · exact cert_92_25
  · exact cert_92_26
  · exact cert_92_27
  · exact cert_92_28
  · exact cert_92_29
  · exact cert_92_30
  · exact cert_92_31
  · exact cert_92_32
  · exact cert_92_33
  · exact cert_92_34
  · exact cert_92_35
  · exact cert_92_36
  · exact cert_92_37
  · exact cert_92_38
  · exact cert_92_39
  · exact cert_92_40
  · exact cert_92_41
  · exact cert_92_42

theorem results_g14 (i : ℕ) (hi : i < (recordsFor 14).size) : CoreResult (recordAt 14 i) := by
  change i < 8 at hi
  interval_cases i
  · exact result_85
  · exact result_86
  · exact result_87
  · exact result_88
  · exact result_89
  · exact result_90
  · exact result_91
  · exact result_92
end MO121687.FiniteGrid
