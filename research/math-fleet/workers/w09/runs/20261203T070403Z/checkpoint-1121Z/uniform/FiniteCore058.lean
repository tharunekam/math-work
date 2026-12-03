import FiniteCaps10
import RowCheck

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000

theorem cert_58_2 : coreCheck r058 2 = true := by decide +kernel
theorem cert_58_3 : coreCheck r058 3 = true := by decide +kernel
theorem cert_58_4 : coreCheck r058 4 = true := by decide +kernel
theorem cert_58_5 : coreCheck r058 5 = true := by decide +kernel
theorem cert_58_6 : coreCheck r058 6 = true := by decide +kernel
theorem cert_58_7 : coreCheck r058 7 = true := by decide +kernel
theorem cert_58_8 : coreCheck r058 8 = true := by decide +kernel
theorem cert_58_9 : coreCheck r058 9 = true := by decide +kernel
theorem cert_58_10 : coreCheck r058 10 = true := by decide +kernel
theorem cert_58_11 : coreCheck r058 11 = true := by decide +kernel
theorem cert_58_12 : coreCheck r058 12 = true := by decide +kernel
theorem cert_58_13 : coreCheck r058 13 = true := by decide +kernel
theorem cert_58_14 : coreCheck r058 14 = true := by decide +kernel
theorem cert_58_15 : coreCheck r058 15 = true := by decide +kernel
theorem cert_58_16 : coreCheck r058 16 = true := by decide +kernel
theorem cert_58_17 : coreCheck r058 17 = true := by decide +kernel
theorem cert_58_18 : coreCheck r058 18 = true := by decide +kernel
theorem cert_58_19 : coreCheck r058 19 = true := by decide +kernel
theorem cert_58_20 : coreCheck r058 20 = true := by decide +kernel
theorem cert_58_21 : coreCheck r058 21 = true := by decide +kernel
theorem cert_58_22 : coreCheck r058 22 = true := by decide +kernel
theorem cert_58_23 : coreCheck r058 23 = true := by decide +kernel
theorem cert_58_24 : coreCheck r058 24 = true := by decide +kernel
theorem cert_58_25 : coreCheck r058 25 = true := by decide +kernel
theorem cert_58_26 : coreCheck r058 26 = true := by decide +kernel
theorem cert_58_27 : coreCheck r058 27 = true := by decide +kernel
theorem cert_58_28 : coreCheck r058 28 = true := by decide +kernel
theorem cert_58_29 : coreCheck r058 29 = true := by decide +kernel
theorem cert_58_30 : coreCheck r058 30 = true := by decide +kernel
theorem result_58 : CoreResult r058 := by
  refine ⟨caps_10,?_⟩
  intro d hd htop
  change d ≤ 30 at htop
  interval_cases d
  · exact cert_58_2
  · exact cert_58_3
  · exact cert_58_4
  · exact cert_58_5
  · exact cert_58_6
  · exact cert_58_7
  · exact cert_58_8
  · exact cert_58_9
  · exact cert_58_10
  · exact cert_58_11
  · exact cert_58_12
  · exact cert_58_13
  · exact cert_58_14
  · exact cert_58_15
  · exact cert_58_16
  · exact cert_58_17
  · exact cert_58_18
  · exact cert_58_19
  · exact cert_58_20
  · exact cert_58_21
  · exact cert_58_22
  · exact cert_58_23
  · exact cert_58_24
  · exact cert_58_25
  · exact cert_58_26
  · exact cert_58_27
  · exact cert_58_28
  · exact cert_58_29
  · exact cert_58_30
end MO121687.FiniteGrid
