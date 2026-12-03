import FiniteCaps10
import RowCheck

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000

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
end MO121687.FiniteGrid
