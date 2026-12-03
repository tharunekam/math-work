import FiniteCaps10
import RowCheck

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000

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
end MO121687.FiniteGrid
