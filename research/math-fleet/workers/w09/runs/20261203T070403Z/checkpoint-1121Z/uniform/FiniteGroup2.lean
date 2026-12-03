import CoreResult
import Mathlib.Tactic.IntervalCases
import FiniteCore000

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000


theorem cert_1_2 : coreCheck r001 2 = true := by decide +kernel
theorem cert_1_3 : coreCheck r001 3 = true := by decide +kernel
theorem cert_1_4 : coreCheck r001 4 = true := by decide +kernel
theorem cert_1_5 : coreCheck r001 5 = true := by decide +kernel
theorem cert_1_6 : coreCheck r001 6 = true := by decide +kernel
theorem result_1 : CoreResult r001 := by
  refine ⟨caps_2,?_⟩
  intro d hd htop
  change d ≤ 6 at htop
  interval_cases d
  · exact cert_1_2
  · exact cert_1_3
  · exact cert_1_4
  · exact cert_1_5
  · exact cert_1_6


theorem cert_2_2 : coreCheck r002 2 = true := by decide +kernel
theorem cert_2_3 : coreCheck r002 3 = true := by decide +kernel
theorem cert_2_4 : coreCheck r002 4 = true := by decide +kernel
theorem cert_2_5 : coreCheck r002 5 = true := by decide +kernel
theorem cert_2_6 : coreCheck r002 6 = true := by decide +kernel
theorem result_2 : CoreResult r002 := by
  refine ⟨caps_2,?_⟩
  intro d hd htop
  change d ≤ 6 at htop
  interval_cases d
  · exact cert_2_2
  · exact cert_2_3
  · exact cert_2_4
  · exact cert_2_5
  · exact cert_2_6


theorem cert_3_2 : coreCheck r003 2 = true := by decide +kernel
theorem cert_3_3 : coreCheck r003 3 = true := by decide +kernel
theorem cert_3_4 : coreCheck r003 4 = true := by decide +kernel
theorem cert_3_5 : coreCheck r003 5 = true := by decide +kernel
theorem cert_3_6 : coreCheck r003 6 = true := by decide +kernel
theorem result_3 : CoreResult r003 := by
  refine ⟨caps_2,?_⟩
  intro d hd htop
  change d ≤ 6 at htop
  interval_cases d
  · exact cert_3_2
  · exact cert_3_3
  · exact cert_3_4
  · exact cert_3_5
  · exact cert_3_6


theorem cert_4_2 : coreCheck r004 2 = true := by decide +kernel
theorem cert_4_3 : coreCheck r004 3 = true := by decide +kernel
theorem cert_4_4 : coreCheck r004 4 = true := by decide +kernel
theorem cert_4_5 : coreCheck r004 5 = true := by decide +kernel
theorem cert_4_6 : coreCheck r004 6 = true := by decide +kernel
theorem result_4 : CoreResult r004 := by
  refine ⟨caps_2,?_⟩
  intro d hd htop
  change d ≤ 6 at htop
  interval_cases d
  · exact cert_4_2
  · exact cert_4_3
  · exact cert_4_4
  · exact cert_4_5
  · exact cert_4_6


theorem cert_5_2 : coreCheck r005 2 = true := by decide +kernel
theorem cert_5_3 : coreCheck r005 3 = true := by decide +kernel
theorem cert_5_4 : coreCheck r005 4 = true := by decide +kernel
theorem cert_5_5 : coreCheck r005 5 = true := by decide +kernel
theorem cert_5_6 : coreCheck r005 6 = true := by decide +kernel
theorem result_5 : CoreResult r005 := by
  refine ⟨caps_2,?_⟩
  intro d hd htop
  change d ≤ 6 at htop
  interval_cases d
  · exact cert_5_2
  · exact cert_5_3
  · exact cert_5_4
  · exact cert_5_5
  · exact cert_5_6


theorem cert_6_2 : coreCheck r006 2 = true := by decide +kernel
theorem cert_6_3 : coreCheck r006 3 = true := by decide +kernel
theorem cert_6_4 : coreCheck r006 4 = true := by decide +kernel
theorem cert_6_5 : coreCheck r006 5 = true := by decide +kernel
theorem cert_6_6 : coreCheck r006 6 = true := by decide +kernel
theorem result_6 : CoreResult r006 := by
  refine ⟨caps_2,?_⟩
  intro d hd htop
  change d ≤ 6 at htop
  interval_cases d
  · exact cert_6_2
  · exact cert_6_3
  · exact cert_6_4
  · exact cert_6_5
  · exact cert_6_6


theorem cert_7_2 : coreCheck r007 2 = true := by decide +kernel
theorem cert_7_3 : coreCheck r007 3 = true := by decide +kernel
theorem cert_7_4 : coreCheck r007 4 = true := by decide +kernel
theorem cert_7_5 : coreCheck r007 5 = true := by decide +kernel
theorem cert_7_6 : coreCheck r007 6 = true := by decide +kernel
theorem result_7 : CoreResult r007 := by
  refine ⟨caps_2,?_⟩
  intro d hd htop
  change d ≤ 6 at htop
  interval_cases d
  · exact cert_7_2
  · exact cert_7_3
  · exact cert_7_4
  · exact cert_7_5
  · exact cert_7_6


theorem cert_8_2 : coreCheck r008 2 = true := by decide +kernel
theorem cert_8_3 : coreCheck r008 3 = true := by decide +kernel
theorem cert_8_4 : coreCheck r008 4 = true := by decide +kernel
theorem cert_8_5 : coreCheck r008 5 = true := by decide +kernel
theorem cert_8_6 : coreCheck r008 6 = true := by decide +kernel
theorem result_8 : CoreResult r008 := by
  refine ⟨caps_2,?_⟩
  intro d hd htop
  change d ≤ 6 at htop
  interval_cases d
  · exact cert_8_2
  · exact cert_8_3
  · exact cert_8_4
  · exact cert_8_5
  · exact cert_8_6

theorem results_g2 (i : ℕ) (hi : i < (recordsFor 2).size) : CoreResult (recordAt 2 i) := by
  change i < 9 at hi
  interval_cases i
  · exact result_0
  · exact result_1
  · exact result_2
  · exact result_3
  · exact result_4
  · exact result_5
  · exact result_6
  · exact result_7
  · exact result_8
end MO121687.FiniteGrid
