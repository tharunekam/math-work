import CoreResult
import Mathlib.Tactic.IntervalCases

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000


private theorem cap_5_2 : capCheck 5 2 4 3 = true := by decide +kernel
private theorem cap_5_3 : capCheck 5 3 4 3 = true := by decide +kernel
private theorem cap_5_4 : capCheck 5 4 4 3 = true := by decide +kernel
private theorem cap_5_5 : capCheck 5 5 4 3 = true := by decide +kernel
private theorem cap_5_6 : capCheck 5 6 4 3 = true := by decide +kernel
private theorem cap_5_7 : capCheck 5 7 4 3 = true := by decide +kernel
private theorem cap_5_8 : capCheck 5 8 4 3 = true := by decide +kernel
private theorem cap_5_9 : capCheck 5 9 4 3 = true := by decide +kernel
private theorem cap_5_10 : capCheck 5 10 4 3 = true := by decide +kernel
private theorem cap_5_11 : capCheck 5 11 4 3 = true := by decide +kernel
private theorem cap_5_12 : capCheck 5 12 4 3 = true := by decide +kernel
private theorem cap_5_13 : capCheck 5 13 4 3 = true := by decide +kernel
private theorem cap_5_14 : capCheck 5 14 4 3 = true := by decide +kernel
private theorem cap_5_15 : capCheck 5 15 4 3 = true := by decide +kernel
theorem caps_5 : CapOK 5 4 3 := by
  intro d hd htop
  change d ≤ 15 at htop
  interval_cases d
  · exact capCheck_sound cap_5_2
  · exact capCheck_sound cap_5_3
  · exact capCheck_sound cap_5_4
  · exact capCheck_sound cap_5_5
  · exact capCheck_sound cap_5_6
  · exact capCheck_sound cap_5_7
  · exact capCheck_sound cap_5_8
  · exact capCheck_sound cap_5_9
  · exact capCheck_sound cap_5_10
  · exact capCheck_sound cap_5_11
  · exact capCheck_sound cap_5_12
  · exact capCheck_sound cap_5_13
  · exact capCheck_sound cap_5_14
  · exact capCheck_sound cap_5_15


theorem cert_24_2 : coreCheck r024 2 = true := by decide +kernel
theorem cert_24_3 : coreCheck r024 3 = true := by decide +kernel
theorem cert_24_4 : coreCheck r024 4 = true := by decide +kernel
theorem cert_24_5 : coreCheck r024 5 = true := by decide +kernel
theorem cert_24_6 : coreCheck r024 6 = true := by decide +kernel
theorem cert_24_7 : coreCheck r024 7 = true := by decide +kernel
theorem cert_24_8 : coreCheck r024 8 = true := by decide +kernel
theorem cert_24_9 : coreCheck r024 9 = true := by decide +kernel
theorem cert_24_10 : coreCheck r024 10 = true := by decide +kernel
theorem cert_24_11 : coreCheck r024 11 = true := by decide +kernel
theorem cert_24_12 : coreCheck r024 12 = true := by decide +kernel
theorem cert_24_13 : coreCheck r024 13 = true := by decide +kernel
theorem cert_24_14 : coreCheck r024 14 = true := by decide +kernel
theorem cert_24_15 : coreCheck r024 15 = true := by decide +kernel
theorem result_24 : CoreResult r024 := by
  refine ⟨caps_5,?_⟩
  intro d hd htop
  change d ≤ 15 at htop
  interval_cases d
  · exact cert_24_2
  · exact cert_24_3
  · exact cert_24_4
  · exact cert_24_5
  · exact cert_24_6
  · exact cert_24_7
  · exact cert_24_8
  · exact cert_24_9
  · exact cert_24_10
  · exact cert_24_11
  · exact cert_24_12
  · exact cert_24_13
  · exact cert_24_14
  · exact cert_24_15


theorem cert_25_2 : coreCheck r025 2 = true := by decide +kernel
theorem cert_25_3 : coreCheck r025 3 = true := by decide +kernel
theorem cert_25_4 : coreCheck r025 4 = true := by decide +kernel
theorem cert_25_5 : coreCheck r025 5 = true := by decide +kernel
theorem cert_25_6 : coreCheck r025 6 = true := by decide +kernel
theorem cert_25_7 : coreCheck r025 7 = true := by decide +kernel
theorem cert_25_8 : coreCheck r025 8 = true := by decide +kernel
theorem cert_25_9 : coreCheck r025 9 = true := by decide +kernel
theorem cert_25_10 : coreCheck r025 10 = true := by decide +kernel
theorem cert_25_11 : coreCheck r025 11 = true := by decide +kernel
theorem cert_25_12 : coreCheck r025 12 = true := by decide +kernel
theorem cert_25_13 : coreCheck r025 13 = true := by decide +kernel
theorem cert_25_14 : coreCheck r025 14 = true := by decide +kernel
theorem cert_25_15 : coreCheck r025 15 = true := by decide +kernel
theorem result_25 : CoreResult r025 := by
  refine ⟨caps_5,?_⟩
  intro d hd htop
  change d ≤ 15 at htop
  interval_cases d
  · exact cert_25_2
  · exact cert_25_3
  · exact cert_25_4
  · exact cert_25_5
  · exact cert_25_6
  · exact cert_25_7
  · exact cert_25_8
  · exact cert_25_9
  · exact cert_25_10
  · exact cert_25_11
  · exact cert_25_12
  · exact cert_25_13
  · exact cert_25_14
  · exact cert_25_15


theorem cert_26_2 : coreCheck r026 2 = true := by decide +kernel
theorem cert_26_3 : coreCheck r026 3 = true := by decide +kernel
theorem cert_26_4 : coreCheck r026 4 = true := by decide +kernel
theorem cert_26_5 : coreCheck r026 5 = true := by decide +kernel
theorem cert_26_6 : coreCheck r026 6 = true := by decide +kernel
theorem cert_26_7 : coreCheck r026 7 = true := by decide +kernel
theorem cert_26_8 : coreCheck r026 8 = true := by decide +kernel
theorem cert_26_9 : coreCheck r026 9 = true := by decide +kernel
theorem cert_26_10 : coreCheck r026 10 = true := by decide +kernel
theorem cert_26_11 : coreCheck r026 11 = true := by decide +kernel
theorem cert_26_12 : coreCheck r026 12 = true := by decide +kernel
theorem cert_26_13 : coreCheck r026 13 = true := by decide +kernel
theorem cert_26_14 : coreCheck r026 14 = true := by decide +kernel
theorem cert_26_15 : coreCheck r026 15 = true := by decide +kernel
theorem result_26 : CoreResult r026 := by
  refine ⟨caps_5,?_⟩
  intro d hd htop
  change d ≤ 15 at htop
  interval_cases d
  · exact cert_26_2
  · exact cert_26_3
  · exact cert_26_4
  · exact cert_26_5
  · exact cert_26_6
  · exact cert_26_7
  · exact cert_26_8
  · exact cert_26_9
  · exact cert_26_10
  · exact cert_26_11
  · exact cert_26_12
  · exact cert_26_13
  · exact cert_26_14
  · exact cert_26_15


theorem cert_27_2 : coreCheck r027 2 = true := by decide +kernel
theorem cert_27_3 : coreCheck r027 3 = true := by decide +kernel
theorem cert_27_4 : coreCheck r027 4 = true := by decide +kernel
theorem cert_27_5 : coreCheck r027 5 = true := by decide +kernel
theorem cert_27_6 : coreCheck r027 6 = true := by decide +kernel
theorem cert_27_7 : coreCheck r027 7 = true := by decide +kernel
theorem cert_27_8 : coreCheck r027 8 = true := by decide +kernel
theorem cert_27_9 : coreCheck r027 9 = true := by decide +kernel
theorem cert_27_10 : coreCheck r027 10 = true := by decide +kernel
theorem cert_27_11 : coreCheck r027 11 = true := by decide +kernel
theorem cert_27_12 : coreCheck r027 12 = true := by decide +kernel
theorem cert_27_13 : coreCheck r027 13 = true := by decide +kernel
theorem cert_27_14 : coreCheck r027 14 = true := by decide +kernel
theorem cert_27_15 : coreCheck r027 15 = true := by decide +kernel
theorem result_27 : CoreResult r027 := by
  refine ⟨caps_5,?_⟩
  intro d hd htop
  change d ≤ 15 at htop
  interval_cases d
  · exact cert_27_2
  · exact cert_27_3
  · exact cert_27_4
  · exact cert_27_5
  · exact cert_27_6
  · exact cert_27_7
  · exact cert_27_8
  · exact cert_27_9
  · exact cert_27_10
  · exact cert_27_11
  · exact cert_27_12
  · exact cert_27_13
  · exact cert_27_14
  · exact cert_27_15


theorem cert_28_2 : coreCheck r028 2 = true := by decide +kernel
theorem cert_28_3 : coreCheck r028 3 = true := by decide +kernel
theorem cert_28_4 : coreCheck r028 4 = true := by decide +kernel
theorem cert_28_5 : coreCheck r028 5 = true := by decide +kernel
theorem cert_28_6 : coreCheck r028 6 = true := by decide +kernel
theorem cert_28_7 : coreCheck r028 7 = true := by decide +kernel
theorem cert_28_8 : coreCheck r028 8 = true := by decide +kernel
theorem cert_28_9 : coreCheck r028 9 = true := by decide +kernel
theorem cert_28_10 : coreCheck r028 10 = true := by decide +kernel
theorem cert_28_11 : coreCheck r028 11 = true := by decide +kernel
theorem cert_28_12 : coreCheck r028 12 = true := by decide +kernel
theorem cert_28_13 : coreCheck r028 13 = true := by decide +kernel
theorem cert_28_14 : coreCheck r028 14 = true := by decide +kernel
theorem cert_28_15 : coreCheck r028 15 = true := by decide +kernel
theorem result_28 : CoreResult r028 := by
  refine ⟨caps_5,?_⟩
  intro d hd htop
  change d ≤ 15 at htop
  interval_cases d
  · exact cert_28_2
  · exact cert_28_3
  · exact cert_28_4
  · exact cert_28_5
  · exact cert_28_6
  · exact cert_28_7
  · exact cert_28_8
  · exact cert_28_9
  · exact cert_28_10
  · exact cert_28_11
  · exact cert_28_12
  · exact cert_28_13
  · exact cert_28_14
  · exact cert_28_15


theorem cert_29_2 : coreCheck r029 2 = true := by decide +kernel
theorem cert_29_3 : coreCheck r029 3 = true := by decide +kernel
theorem cert_29_4 : coreCheck r029 4 = true := by decide +kernel
theorem cert_29_5 : coreCheck r029 5 = true := by decide +kernel
theorem cert_29_6 : coreCheck r029 6 = true := by decide +kernel
theorem cert_29_7 : coreCheck r029 7 = true := by decide +kernel
theorem cert_29_8 : coreCheck r029 8 = true := by decide +kernel
theorem cert_29_9 : coreCheck r029 9 = true := by decide +kernel
theorem cert_29_10 : coreCheck r029 10 = true := by decide +kernel
theorem cert_29_11 : coreCheck r029 11 = true := by decide +kernel
theorem cert_29_12 : coreCheck r029 12 = true := by decide +kernel
theorem cert_29_13 : coreCheck r029 13 = true := by decide +kernel
theorem cert_29_14 : coreCheck r029 14 = true := by decide +kernel
theorem cert_29_15 : coreCheck r029 15 = true := by decide +kernel
theorem result_29 : CoreResult r029 := by
  refine ⟨caps_5,?_⟩
  intro d hd htop
  change d ≤ 15 at htop
  interval_cases d
  · exact cert_29_2
  · exact cert_29_3
  · exact cert_29_4
  · exact cert_29_5
  · exact cert_29_6
  · exact cert_29_7
  · exact cert_29_8
  · exact cert_29_9
  · exact cert_29_10
  · exact cert_29_11
  · exact cert_29_12
  · exact cert_29_13
  · exact cert_29_14
  · exact cert_29_15

theorem results_g5 (i : ℕ) (hi : i < (recordsFor 5).size) : CoreResult (recordAt 5 i) := by
  change i < 6 at hi
  interval_cases i
  · exact result_24
  · exact result_25
  · exact result_26
  · exact result_27
  · exact result_28
  · exact result_29
end MO121687.FiniteGrid
