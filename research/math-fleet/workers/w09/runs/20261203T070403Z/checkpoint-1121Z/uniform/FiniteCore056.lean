import FiniteCaps10
import RowCheck

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000

theorem cert_56_2 : coreCheck r056 2 = true := by decide +kernel
theorem cert_56_3 : coreCheck r056 3 = true := by decide +kernel
theorem cert_56_4 : coreCheck r056 4 = true := by decide +kernel
theorem cert_56_5 : coreCheck r056 5 = true := by decide +kernel
theorem cert_56_6 : coreCheck r056 6 = true := by decide +kernel
theorem cert_56_7 : coreCheck r056 7 = true := by decide +kernel
theorem cert_56_8 : coreCheck r056 8 = true := by decide +kernel
theorem cert_56_9 : coreCheck r056 9 = true := by decide +kernel
theorem cert_56_10 : coreCheck r056 10 = true := by decide +kernel
theorem cert_56_11 : coreCheck r056 11 = true := by decide +kernel
theorem cert_56_12 : coreCheck r056 12 = true := by decide +kernel
theorem cert_56_13 : coreCheck r056 13 = true := by decide +kernel
theorem cert_56_14 : coreCheck r056 14 = true := by decide +kernel
theorem cert_56_15 : coreCheck r056 15 = true := by decide +kernel
theorem cert_56_16 : coreCheck r056 16 = true := by decide +kernel
theorem cert_56_17 : coreCheck r056 17 = true := by decide +kernel
theorem cert_56_18 : coreCheck r056 18 = true := by decide +kernel
theorem cert_56_19 : coreCheck r056 19 = true := by decide +kernel
theorem cert_56_20 : coreCheck r056 20 = true := by decide +kernel
theorem cert_56_21 : coreCheck r056 21 = true := by decide +kernel
theorem cert_56_22 : coreCheck r056 22 = true := by decide +kernel
theorem cert_56_23 : coreCheck r056 23 = true := by decide +kernel
theorem cert_56_24 : coreCheck r056 24 = true := by decide +kernel
theorem cert_56_25 : coreCheck r056 25 = true := by decide +kernel
theorem cert_56_26 : coreCheck r056 26 = true := by decide +kernel
theorem cert_56_27 : coreCheck r056 27 = true := by decide +kernel
theorem cert_56_28 : coreCheck r056 28 = true := by decide +kernel
theorem cert_56_29 : coreCheck r056 29 = true := by decide +kernel
theorem cert_56_30 : coreCheck r056 30 = true := by decide +kernel
theorem result_56 : CoreResult r056 := by
  refine ⟨caps_10,?_⟩
  intro d hd htop
  change d ≤ 30 at htop
  interval_cases d
  · exact cert_56_2
  · exact cert_56_3
  · exact cert_56_4
  · exact cert_56_5
  · exact cert_56_6
  · exact cert_56_7
  · exact cert_56_8
  · exact cert_56_9
  · exact cert_56_10
  · exact cert_56_11
  · exact cert_56_12
  · exact cert_56_13
  · exact cert_56_14
  · exact cert_56_15
  · exact cert_56_16
  · exact cert_56_17
  · exact cert_56_18
  · exact cert_56_19
  · exact cert_56_20
  · exact cert_56_21
  · exact cert_56_22
  · exact cert_56_23
  · exact cert_56_24
  · exact cert_56_25
  · exact cert_56_26
  · exact cert_56_27
  · exact cert_56_28
  · exact cert_56_29
  · exact cert_56_30
end MO121687.FiniteGrid
