import CoreResult
import Mathlib.Tactic.IntervalCases

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000


private theorem cap_9_2 : capCheck 9 2 7 5 = true := by decide +kernel
private theorem cap_9_3 : capCheck 9 3 7 5 = true := by decide +kernel
private theorem cap_9_4 : capCheck 9 4 7 5 = true := by decide +kernel
private theorem cap_9_5 : capCheck 9 5 7 5 = true := by decide +kernel
private theorem cap_9_6 : capCheck 9 6 7 5 = true := by decide +kernel
private theorem cap_9_7 : capCheck 9 7 7 5 = true := by decide +kernel
private theorem cap_9_8 : capCheck 9 8 7 5 = true := by decide +kernel
private theorem cap_9_9 : capCheck 9 9 7 5 = true := by decide +kernel
private theorem cap_9_10 : capCheck 9 10 7 5 = true := by decide +kernel
private theorem cap_9_11 : capCheck 9 11 7 5 = true := by decide +kernel
private theorem cap_9_12 : capCheck 9 12 7 5 = true := by decide +kernel
private theorem cap_9_13 : capCheck 9 13 7 5 = true := by decide +kernel
private theorem cap_9_14 : capCheck 9 14 7 5 = true := by decide +kernel
private theorem cap_9_15 : capCheck 9 15 7 5 = true := by decide +kernel
private theorem cap_9_16 : capCheck 9 16 7 5 = true := by decide +kernel
private theorem cap_9_17 : capCheck 9 17 7 5 = true := by decide +kernel
private theorem cap_9_18 : capCheck 9 18 7 5 = true := by decide +kernel
private theorem cap_9_19 : capCheck 9 19 7 5 = true := by decide +kernel
private theorem cap_9_20 : capCheck 9 20 7 5 = true := by decide +kernel
private theorem cap_9_21 : capCheck 9 21 7 5 = true := by decide +kernel
private theorem cap_9_22 : capCheck 9 22 7 5 = true := by decide +kernel
private theorem cap_9_23 : capCheck 9 23 7 5 = true := by decide +kernel
private theorem cap_9_24 : capCheck 9 24 7 5 = true := by decide +kernel
private theorem cap_9_25 : capCheck 9 25 7 5 = true := by decide +kernel
private theorem cap_9_26 : capCheck 9 26 7 5 = true := by decide +kernel
private theorem cap_9_27 : capCheck 9 27 7 5 = true := by decide +kernel
theorem caps_9 : CapOK 9 7 5 := by
  intro d hd htop
  change d ≤ 27 at htop
  interval_cases d
  · exact capCheck_sound cap_9_2
  · exact capCheck_sound cap_9_3
  · exact capCheck_sound cap_9_4
  · exact capCheck_sound cap_9_5
  · exact capCheck_sound cap_9_6
  · exact capCheck_sound cap_9_7
  · exact capCheck_sound cap_9_8
  · exact capCheck_sound cap_9_9
  · exact capCheck_sound cap_9_10
  · exact capCheck_sound cap_9_11
  · exact capCheck_sound cap_9_12
  · exact capCheck_sound cap_9_13
  · exact capCheck_sound cap_9_14
  · exact capCheck_sound cap_9_15
  · exact capCheck_sound cap_9_16
  · exact capCheck_sound cap_9_17
  · exact capCheck_sound cap_9_18
  · exact capCheck_sound cap_9_19
  · exact capCheck_sound cap_9_20
  · exact capCheck_sound cap_9_21
  · exact capCheck_sound cap_9_22
  · exact capCheck_sound cap_9_23
  · exact capCheck_sound cap_9_24
  · exact capCheck_sound cap_9_25
  · exact capCheck_sound cap_9_26
  · exact capCheck_sound cap_9_27


theorem cert_48_2 : coreCheck r048 2 = true := by decide +kernel
theorem cert_48_3 : coreCheck r048 3 = true := by decide +kernel
theorem cert_48_4 : coreCheck r048 4 = true := by decide +kernel
theorem cert_48_5 : coreCheck r048 5 = true := by decide +kernel
theorem cert_48_6 : coreCheck r048 6 = true := by decide +kernel
theorem cert_48_7 : coreCheck r048 7 = true := by decide +kernel
theorem cert_48_8 : coreCheck r048 8 = true := by decide +kernel
theorem cert_48_9 : coreCheck r048 9 = true := by decide +kernel
theorem cert_48_10 : coreCheck r048 10 = true := by decide +kernel
theorem cert_48_11 : coreCheck r048 11 = true := by decide +kernel
theorem cert_48_12 : coreCheck r048 12 = true := by decide +kernel
theorem cert_48_13 : coreCheck r048 13 = true := by decide +kernel
theorem cert_48_14 : coreCheck r048 14 = true := by decide +kernel
theorem cert_48_15 : coreCheck r048 15 = true := by decide +kernel
theorem cert_48_16 : coreCheck r048 16 = true := by decide +kernel
theorem cert_48_17 : coreCheck r048 17 = true := by decide +kernel
theorem cert_48_18 : coreCheck r048 18 = true := by decide +kernel
theorem cert_48_19 : coreCheck r048 19 = true := by decide +kernel
theorem cert_48_20 : coreCheck r048 20 = true := by decide +kernel
theorem cert_48_21 : coreCheck r048 21 = true := by decide +kernel
theorem cert_48_22 : coreCheck r048 22 = true := by decide +kernel
theorem cert_48_23 : coreCheck r048 23 = true := by decide +kernel
theorem cert_48_24 : coreCheck r048 24 = true := by decide +kernel
theorem cert_48_25 : coreCheck r048 25 = true := by decide +kernel
theorem cert_48_26 : coreCheck r048 26 = true := by decide +kernel
theorem cert_48_27 : coreCheck r048 27 = true := by decide +kernel
theorem result_48 : CoreResult r048 := by
  refine ⟨caps_9,?_⟩
  intro d hd htop
  change d ≤ 27 at htop
  interval_cases d
  · exact cert_48_2
  · exact cert_48_3
  · exact cert_48_4
  · exact cert_48_5
  · exact cert_48_6
  · exact cert_48_7
  · exact cert_48_8
  · exact cert_48_9
  · exact cert_48_10
  · exact cert_48_11
  · exact cert_48_12
  · exact cert_48_13
  · exact cert_48_14
  · exact cert_48_15
  · exact cert_48_16
  · exact cert_48_17
  · exact cert_48_18
  · exact cert_48_19
  · exact cert_48_20
  · exact cert_48_21
  · exact cert_48_22
  · exact cert_48_23
  · exact cert_48_24
  · exact cert_48_25
  · exact cert_48_26
  · exact cert_48_27


theorem cert_49_2 : coreCheck r049 2 = true := by decide +kernel
theorem cert_49_3 : coreCheck r049 3 = true := by decide +kernel
theorem cert_49_4 : coreCheck r049 4 = true := by decide +kernel
theorem cert_49_5 : coreCheck r049 5 = true := by decide +kernel
theorem cert_49_6 : coreCheck r049 6 = true := by decide +kernel
theorem cert_49_7 : coreCheck r049 7 = true := by decide +kernel
theorem cert_49_8 : coreCheck r049 8 = true := by decide +kernel
theorem cert_49_9 : coreCheck r049 9 = true := by decide +kernel
theorem cert_49_10 : coreCheck r049 10 = true := by decide +kernel
theorem cert_49_11 : coreCheck r049 11 = true := by decide +kernel
theorem cert_49_12 : coreCheck r049 12 = true := by decide +kernel
theorem cert_49_13 : coreCheck r049 13 = true := by decide +kernel
theorem cert_49_14 : coreCheck r049 14 = true := by decide +kernel
theorem cert_49_15 : coreCheck r049 15 = true := by decide +kernel
theorem cert_49_16 : coreCheck r049 16 = true := by decide +kernel
theorem cert_49_17 : coreCheck r049 17 = true := by decide +kernel
theorem cert_49_18 : coreCheck r049 18 = true := by decide +kernel
theorem cert_49_19 : coreCheck r049 19 = true := by decide +kernel
theorem cert_49_20 : coreCheck r049 20 = true := by decide +kernel
theorem cert_49_21 : coreCheck r049 21 = true := by decide +kernel
theorem cert_49_22 : coreCheck r049 22 = true := by decide +kernel
theorem cert_49_23 : coreCheck r049 23 = true := by decide +kernel
theorem cert_49_24 : coreCheck r049 24 = true := by decide +kernel
theorem cert_49_25 : coreCheck r049 25 = true := by decide +kernel
theorem cert_49_26 : coreCheck r049 26 = true := by decide +kernel
theorem cert_49_27 : coreCheck r049 27 = true := by decide +kernel
theorem result_49 : CoreResult r049 := by
  refine ⟨caps_9,?_⟩
  intro d hd htop
  change d ≤ 27 at htop
  interval_cases d
  · exact cert_49_2
  · exact cert_49_3
  · exact cert_49_4
  · exact cert_49_5
  · exact cert_49_6
  · exact cert_49_7
  · exact cert_49_8
  · exact cert_49_9
  · exact cert_49_10
  · exact cert_49_11
  · exact cert_49_12
  · exact cert_49_13
  · exact cert_49_14
  · exact cert_49_15
  · exact cert_49_16
  · exact cert_49_17
  · exact cert_49_18
  · exact cert_49_19
  · exact cert_49_20
  · exact cert_49_21
  · exact cert_49_22
  · exact cert_49_23
  · exact cert_49_24
  · exact cert_49_25
  · exact cert_49_26
  · exact cert_49_27


theorem cert_50_2 : coreCheck r050 2 = true := by decide +kernel
theorem cert_50_3 : coreCheck r050 3 = true := by decide +kernel
theorem cert_50_4 : coreCheck r050 4 = true := by decide +kernel
theorem cert_50_5 : coreCheck r050 5 = true := by decide +kernel
theorem cert_50_6 : coreCheck r050 6 = true := by decide +kernel
theorem cert_50_7 : coreCheck r050 7 = true := by decide +kernel
theorem cert_50_8 : coreCheck r050 8 = true := by decide +kernel
theorem cert_50_9 : coreCheck r050 9 = true := by decide +kernel
theorem cert_50_10 : coreCheck r050 10 = true := by decide +kernel
theorem cert_50_11 : coreCheck r050 11 = true := by decide +kernel
theorem cert_50_12 : coreCheck r050 12 = true := by decide +kernel
theorem cert_50_13 : coreCheck r050 13 = true := by decide +kernel
theorem cert_50_14 : coreCheck r050 14 = true := by decide +kernel
theorem cert_50_15 : coreCheck r050 15 = true := by decide +kernel
theorem cert_50_16 : coreCheck r050 16 = true := by decide +kernel
theorem cert_50_17 : coreCheck r050 17 = true := by decide +kernel
theorem cert_50_18 : coreCheck r050 18 = true := by decide +kernel
theorem cert_50_19 : coreCheck r050 19 = true := by decide +kernel
theorem cert_50_20 : coreCheck r050 20 = true := by decide +kernel
theorem cert_50_21 : coreCheck r050 21 = true := by decide +kernel
theorem cert_50_22 : coreCheck r050 22 = true := by decide +kernel
theorem cert_50_23 : coreCheck r050 23 = true := by decide +kernel
theorem cert_50_24 : coreCheck r050 24 = true := by decide +kernel
theorem cert_50_25 : coreCheck r050 25 = true := by decide +kernel
theorem cert_50_26 : coreCheck r050 26 = true := by decide +kernel
theorem cert_50_27 : coreCheck r050 27 = true := by decide +kernel
theorem result_50 : CoreResult r050 := by
  refine ⟨caps_9,?_⟩
  intro d hd htop
  change d ≤ 27 at htop
  interval_cases d
  · exact cert_50_2
  · exact cert_50_3
  · exact cert_50_4
  · exact cert_50_5
  · exact cert_50_6
  · exact cert_50_7
  · exact cert_50_8
  · exact cert_50_9
  · exact cert_50_10
  · exact cert_50_11
  · exact cert_50_12
  · exact cert_50_13
  · exact cert_50_14
  · exact cert_50_15
  · exact cert_50_16
  · exact cert_50_17
  · exact cert_50_18
  · exact cert_50_19
  · exact cert_50_20
  · exact cert_50_21
  · exact cert_50_22
  · exact cert_50_23
  · exact cert_50_24
  · exact cert_50_25
  · exact cert_50_26
  · exact cert_50_27


theorem cert_51_2 : coreCheck r051 2 = true := by decide +kernel
theorem cert_51_3 : coreCheck r051 3 = true := by decide +kernel
theorem cert_51_4 : coreCheck r051 4 = true := by decide +kernel
theorem cert_51_5 : coreCheck r051 5 = true := by decide +kernel
theorem cert_51_6 : coreCheck r051 6 = true := by decide +kernel
theorem cert_51_7 : coreCheck r051 7 = true := by decide +kernel
theorem cert_51_8 : coreCheck r051 8 = true := by decide +kernel
theorem cert_51_9 : coreCheck r051 9 = true := by decide +kernel
theorem cert_51_10 : coreCheck r051 10 = true := by decide +kernel
theorem cert_51_11 : coreCheck r051 11 = true := by decide +kernel
theorem cert_51_12 : coreCheck r051 12 = true := by decide +kernel
theorem cert_51_13 : coreCheck r051 13 = true := by decide +kernel
theorem cert_51_14 : coreCheck r051 14 = true := by decide +kernel
theorem cert_51_15 : coreCheck r051 15 = true := by decide +kernel
theorem cert_51_16 : coreCheck r051 16 = true := by decide +kernel
theorem cert_51_17 : coreCheck r051 17 = true := by decide +kernel
theorem cert_51_18 : coreCheck r051 18 = true := by decide +kernel
theorem cert_51_19 : coreCheck r051 19 = true := by decide +kernel
theorem cert_51_20 : coreCheck r051 20 = true := by decide +kernel
theorem cert_51_21 : coreCheck r051 21 = true := by decide +kernel
theorem cert_51_22 : coreCheck r051 22 = true := by decide +kernel
theorem cert_51_23 : coreCheck r051 23 = true := by decide +kernel
theorem cert_51_24 : coreCheck r051 24 = true := by decide +kernel
theorem cert_51_25 : coreCheck r051 25 = true := by decide +kernel
theorem cert_51_26 : coreCheck r051 26 = true := by decide +kernel
theorem cert_51_27 : coreCheck r051 27 = true := by decide +kernel
theorem result_51 : CoreResult r051 := by
  refine ⟨caps_9,?_⟩
  intro d hd htop
  change d ≤ 27 at htop
  interval_cases d
  · exact cert_51_2
  · exact cert_51_3
  · exact cert_51_4
  · exact cert_51_5
  · exact cert_51_6
  · exact cert_51_7
  · exact cert_51_8
  · exact cert_51_9
  · exact cert_51_10
  · exact cert_51_11
  · exact cert_51_12
  · exact cert_51_13
  · exact cert_51_14
  · exact cert_51_15
  · exact cert_51_16
  · exact cert_51_17
  · exact cert_51_18
  · exact cert_51_19
  · exact cert_51_20
  · exact cert_51_21
  · exact cert_51_22
  · exact cert_51_23
  · exact cert_51_24
  · exact cert_51_25
  · exact cert_51_26
  · exact cert_51_27


theorem cert_52_2 : coreCheck r052 2 = true := by decide +kernel
theorem cert_52_3 : coreCheck r052 3 = true := by decide +kernel
theorem cert_52_4 : coreCheck r052 4 = true := by decide +kernel
theorem cert_52_5 : coreCheck r052 5 = true := by decide +kernel
theorem cert_52_6 : coreCheck r052 6 = true := by decide +kernel
theorem cert_52_7 : coreCheck r052 7 = true := by decide +kernel
theorem cert_52_8 : coreCheck r052 8 = true := by decide +kernel
theorem cert_52_9 : coreCheck r052 9 = true := by decide +kernel
theorem cert_52_10 : coreCheck r052 10 = true := by decide +kernel
theorem cert_52_11 : coreCheck r052 11 = true := by decide +kernel
theorem cert_52_12 : coreCheck r052 12 = true := by decide +kernel
theorem cert_52_13 : coreCheck r052 13 = true := by decide +kernel
theorem cert_52_14 : coreCheck r052 14 = true := by decide +kernel
theorem cert_52_15 : coreCheck r052 15 = true := by decide +kernel
theorem cert_52_16 : coreCheck r052 16 = true := by decide +kernel
theorem cert_52_17 : coreCheck r052 17 = true := by decide +kernel
theorem cert_52_18 : coreCheck r052 18 = true := by decide +kernel
theorem cert_52_19 : coreCheck r052 19 = true := by decide +kernel
theorem cert_52_20 : coreCheck r052 20 = true := by decide +kernel
theorem cert_52_21 : coreCheck r052 21 = true := by decide +kernel
theorem cert_52_22 : coreCheck r052 22 = true := by decide +kernel
theorem cert_52_23 : coreCheck r052 23 = true := by decide +kernel
theorem cert_52_24 : coreCheck r052 24 = true := by decide +kernel
theorem cert_52_25 : coreCheck r052 25 = true := by decide +kernel
theorem cert_52_26 : coreCheck r052 26 = true := by decide +kernel
theorem cert_52_27 : coreCheck r052 27 = true := by decide +kernel
theorem result_52 : CoreResult r052 := by
  refine ⟨caps_9,?_⟩
  intro d hd htop
  change d ≤ 27 at htop
  interval_cases d
  · exact cert_52_2
  · exact cert_52_3
  · exact cert_52_4
  · exact cert_52_5
  · exact cert_52_6
  · exact cert_52_7
  · exact cert_52_8
  · exact cert_52_9
  · exact cert_52_10
  · exact cert_52_11
  · exact cert_52_12
  · exact cert_52_13
  · exact cert_52_14
  · exact cert_52_15
  · exact cert_52_16
  · exact cert_52_17
  · exact cert_52_18
  · exact cert_52_19
  · exact cert_52_20
  · exact cert_52_21
  · exact cert_52_22
  · exact cert_52_23
  · exact cert_52_24
  · exact cert_52_25
  · exact cert_52_26
  · exact cert_52_27


theorem cert_53_2 : coreCheck r053 2 = true := by decide +kernel
theorem cert_53_3 : coreCheck r053 3 = true := by decide +kernel
theorem cert_53_4 : coreCheck r053 4 = true := by decide +kernel
theorem cert_53_5 : coreCheck r053 5 = true := by decide +kernel
theorem cert_53_6 : coreCheck r053 6 = true := by decide +kernel
theorem cert_53_7 : coreCheck r053 7 = true := by decide +kernel
theorem cert_53_8 : coreCheck r053 8 = true := by decide +kernel
theorem cert_53_9 : coreCheck r053 9 = true := by decide +kernel
theorem cert_53_10 : coreCheck r053 10 = true := by decide +kernel
theorem cert_53_11 : coreCheck r053 11 = true := by decide +kernel
theorem cert_53_12 : coreCheck r053 12 = true := by decide +kernel
theorem cert_53_13 : coreCheck r053 13 = true := by decide +kernel
theorem cert_53_14 : coreCheck r053 14 = true := by decide +kernel
theorem cert_53_15 : coreCheck r053 15 = true := by decide +kernel
theorem cert_53_16 : coreCheck r053 16 = true := by decide +kernel
theorem cert_53_17 : coreCheck r053 17 = true := by decide +kernel
theorem cert_53_18 : coreCheck r053 18 = true := by decide +kernel
theorem cert_53_19 : coreCheck r053 19 = true := by decide +kernel
theorem cert_53_20 : coreCheck r053 20 = true := by decide +kernel
theorem cert_53_21 : coreCheck r053 21 = true := by decide +kernel
theorem cert_53_22 : coreCheck r053 22 = true := by decide +kernel
theorem cert_53_23 : coreCheck r053 23 = true := by decide +kernel
theorem cert_53_24 : coreCheck r053 24 = true := by decide +kernel
theorem cert_53_25 : coreCheck r053 25 = true := by decide +kernel
theorem cert_53_26 : coreCheck r053 26 = true := by decide +kernel
theorem cert_53_27 : coreCheck r053 27 = true := by decide +kernel
theorem result_53 : CoreResult r053 := by
  refine ⟨caps_9,?_⟩
  intro d hd htop
  change d ≤ 27 at htop
  interval_cases d
  · exact cert_53_2
  · exact cert_53_3
  · exact cert_53_4
  · exact cert_53_5
  · exact cert_53_6
  · exact cert_53_7
  · exact cert_53_8
  · exact cert_53_9
  · exact cert_53_10
  · exact cert_53_11
  · exact cert_53_12
  · exact cert_53_13
  · exact cert_53_14
  · exact cert_53_15
  · exact cert_53_16
  · exact cert_53_17
  · exact cert_53_18
  · exact cert_53_19
  · exact cert_53_20
  · exact cert_53_21
  · exact cert_53_22
  · exact cert_53_23
  · exact cert_53_24
  · exact cert_53_25
  · exact cert_53_26
  · exact cert_53_27


theorem cert_54_2 : coreCheck r054 2 = true := by decide +kernel
theorem cert_54_3 : coreCheck r054 3 = true := by decide +kernel
theorem cert_54_4 : coreCheck r054 4 = true := by decide +kernel
theorem cert_54_5 : coreCheck r054 5 = true := by decide +kernel
theorem cert_54_6 : coreCheck r054 6 = true := by decide +kernel
theorem cert_54_7 : coreCheck r054 7 = true := by decide +kernel
theorem cert_54_8 : coreCheck r054 8 = true := by decide +kernel
theorem cert_54_9 : coreCheck r054 9 = true := by decide +kernel
theorem cert_54_10 : coreCheck r054 10 = true := by decide +kernel
theorem cert_54_11 : coreCheck r054 11 = true := by decide +kernel
theorem cert_54_12 : coreCheck r054 12 = true := by decide +kernel
theorem cert_54_13 : coreCheck r054 13 = true := by decide +kernel
theorem cert_54_14 : coreCheck r054 14 = true := by decide +kernel
theorem cert_54_15 : coreCheck r054 15 = true := by decide +kernel
theorem cert_54_16 : coreCheck r054 16 = true := by decide +kernel
theorem cert_54_17 : coreCheck r054 17 = true := by decide +kernel
theorem cert_54_18 : coreCheck r054 18 = true := by decide +kernel
theorem cert_54_19 : coreCheck r054 19 = true := by decide +kernel
theorem cert_54_20 : coreCheck r054 20 = true := by decide +kernel
theorem cert_54_21 : coreCheck r054 21 = true := by decide +kernel
theorem cert_54_22 : coreCheck r054 22 = true := by decide +kernel
theorem cert_54_23 : coreCheck r054 23 = true := by decide +kernel
theorem cert_54_24 : coreCheck r054 24 = true := by decide +kernel
theorem cert_54_25 : coreCheck r054 25 = true := by decide +kernel
theorem cert_54_26 : coreCheck r054 26 = true := by decide +kernel
theorem cert_54_27 : coreCheck r054 27 = true := by decide +kernel
theorem result_54 : CoreResult r054 := by
  refine ⟨caps_9,?_⟩
  intro d hd htop
  change d ≤ 27 at htop
  interval_cases d
  · exact cert_54_2
  · exact cert_54_3
  · exact cert_54_4
  · exact cert_54_5
  · exact cert_54_6
  · exact cert_54_7
  · exact cert_54_8
  · exact cert_54_9
  · exact cert_54_10
  · exact cert_54_11
  · exact cert_54_12
  · exact cert_54_13
  · exact cert_54_14
  · exact cert_54_15
  · exact cert_54_16
  · exact cert_54_17
  · exact cert_54_18
  · exact cert_54_19
  · exact cert_54_20
  · exact cert_54_21
  · exact cert_54_22
  · exact cert_54_23
  · exact cert_54_24
  · exact cert_54_25
  · exact cert_54_26
  · exact cert_54_27

theorem results_g9 (i : ℕ) (hi : i < (recordsFor 9).size) : CoreResult (recordAt 9 i) := by
  change i < 7 at hi
  interval_cases i
  · exact result_48
  · exact result_49
  · exact result_50
  · exact result_51
  · exact result_52
  · exact result_53
  · exact result_54
end MO121687.FiniteGrid
