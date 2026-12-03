import FiniteCaps10
import RowCheck

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000

theorem cert_59_2 : coreCheck r059 2 = true := by decide +kernel
theorem cert_59_3 : coreCheck r059 3 = true := by decide +kernel
theorem cert_59_4 : coreCheck r059 4 = true := by decide +kernel
theorem cert_59_5 : coreCheck r059 5 = true := by decide +kernel
theorem cert_59_6 : coreCheck r059 6 = true := by decide +kernel
theorem cert_59_7 : coreCheck r059 7 = true := by decide +kernel
theorem cert_59_8 : coreCheck r059 8 = true := by decide +kernel
theorem cert_59_9 : coreCheck r059 9 = true := by decide +kernel
theorem cert_59_10 : coreCheck r059 10 = true := by decide +kernel
theorem cert_59_11 : coreCheck r059 11 = true := by decide +kernel
theorem cert_59_12 : coreCheck r059 12 = true := by decide +kernel
theorem cert_59_13 : coreCheck r059 13 = true := by decide +kernel
theorem cert_59_14 : coreCheck r059 14 = true := by decide +kernel
theorem cert_59_15 : coreCheck r059 15 = true := by decide +kernel
theorem cert_59_16 : coreCheck r059 16 = true := by decide +kernel
theorem cert_59_17 : coreCheck r059 17 = true := by decide +kernel
theorem cert_59_18 : coreCheck r059 18 = true := by decide +kernel
theorem cert_59_19 : coreCheck r059 19 = true := by decide +kernel
theorem cert_59_20 : coreCheck r059 20 = true := by decide +kernel
theorem cert_59_21 : coreCheck r059 21 = true := by decide +kernel
theorem cert_59_22 : coreCheck r059 22 = true := by decide +kernel
theorem cert_59_23 : coreCheck r059 23 = true := by decide +kernel
theorem cert_59_24 : coreCheck r059 24 = true := by decide +kernel
theorem cert_59_25 : coreCheck r059 25 = true := by decide +kernel
theorem cert_59_26 : coreCheck r059 26 = true := by decide +kernel
theorem cert_59_27 : coreCheck r059 27 = true := by decide +kernel
theorem cert_59_28 : coreCheck r059 28 = true := by decide +kernel
theorem cert_59_29 : coreCheck r059 29 = true := by decide +kernel
theorem cert_59_30 : coreCheck r059 30 = true := by decide +kernel
theorem result_59 : CoreResult r059 := by
  refine ⟨caps_10,?_⟩
  intro d hd htop
  change d ≤ 30 at htop
  interval_cases d
  · exact cert_59_2
  · exact cert_59_3
  · exact cert_59_4
  · exact cert_59_5
  · exact cert_59_6
  · exact cert_59_7
  · exact cert_59_8
  · exact cert_59_9
  · exact cert_59_10
  · exact cert_59_11
  · exact cert_59_12
  · exact cert_59_13
  · exact cert_59_14
  · exact cert_59_15
  · exact cert_59_16
  · exact cert_59_17
  · exact cert_59_18
  · exact cert_59_19
  · exact cert_59_20
  · exact cert_59_21
  · exact cert_59_22
  · exact cert_59_23
  · exact cert_59_24
  · exact cert_59_25
  · exact cert_59_26
  · exact cert_59_27
  · exact cert_59_28
  · exact cert_59_29
  · exact cert_59_30
end MO121687.FiniteGrid
