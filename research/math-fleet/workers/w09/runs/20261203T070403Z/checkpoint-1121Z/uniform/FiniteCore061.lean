import FiniteCaps10
import RowCheck

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000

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
end MO121687.FiniteGrid
