import FiniteCaps10
import RowCheck

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000

theorem cert_55_2 : coreCheck r055 2 = true := by decide +kernel
theorem cert_55_3 : coreCheck r055 3 = true := by decide +kernel
theorem cert_55_4 : coreCheck r055 4 = true := by decide +kernel
theorem cert_55_5 : coreCheck r055 5 = true := by decide +kernel
theorem cert_55_6 : coreCheck r055 6 = true := by decide +kernel
theorem cert_55_7 : coreCheck r055 7 = true := by decide +kernel
theorem cert_55_8 : coreCheck r055 8 = true := by decide +kernel
theorem cert_55_9 : coreCheck r055 9 = true := by decide +kernel
theorem cert_55_10 : coreCheck r055 10 = true := by decide +kernel
theorem cert_55_11 : coreCheck r055 11 = true := by decide +kernel
theorem cert_55_12 : coreCheck r055 12 = true := by decide +kernel
theorem cert_55_13 : coreCheck r055 13 = true := by decide +kernel
theorem cert_55_14 : coreCheck r055 14 = true := by decide +kernel
theorem cert_55_15 : coreCheck r055 15 = true := by decide +kernel
theorem cert_55_16 : coreCheck r055 16 = true := by decide +kernel
theorem cert_55_17 : coreCheck r055 17 = true := by decide +kernel
theorem cert_55_18 : coreCheck r055 18 = true := by decide +kernel
theorem cert_55_19 : coreCheck r055 19 = true := by decide +kernel
theorem cert_55_20 : coreCheck r055 20 = true := by decide +kernel
theorem cert_55_21 : coreCheck r055 21 = true := by decide +kernel
theorem cert_55_22 : coreCheck r055 22 = true := by decide +kernel
theorem cert_55_23 : coreCheck r055 23 = true := by decide +kernel
theorem cert_55_24 : coreCheck r055 24 = true := by decide +kernel
theorem cert_55_25 : coreCheck r055 25 = true := by decide +kernel
theorem cert_55_26 : coreCheck r055 26 = true := by decide +kernel
theorem cert_55_27 : coreCheck r055 27 = true := by decide +kernel
theorem cert_55_28 : coreCheck r055 28 = true := by decide +kernel
theorem cert_55_29 : coreCheck r055 29 = true := by decide +kernel
theorem cert_55_30 : coreCheck r055 30 = true := by decide +kernel
theorem result_55 : CoreResult r055 := by
  refine ⟨caps_10,?_⟩
  intro d hd htop
  change d ≤ 30 at htop
  interval_cases d
  · exact cert_55_2
  · exact cert_55_3
  · exact cert_55_4
  · exact cert_55_5
  · exact cert_55_6
  · exact cert_55_7
  · exact cert_55_8
  · exact cert_55_9
  · exact cert_55_10
  · exact cert_55_11
  · exact cert_55_12
  · exact cert_55_13
  · exact cert_55_14
  · exact cert_55_15
  · exact cert_55_16
  · exact cert_55_17
  · exact cert_55_18
  · exact cert_55_19
  · exact cert_55_20
  · exact cert_55_21
  · exact cert_55_22
  · exact cert_55_23
  · exact cert_55_24
  · exact cert_55_25
  · exact cert_55_26
  · exact cert_55_27
  · exact cert_55_28
  · exact cert_55_29
  · exact cert_55_30
end MO121687.FiniteGrid
