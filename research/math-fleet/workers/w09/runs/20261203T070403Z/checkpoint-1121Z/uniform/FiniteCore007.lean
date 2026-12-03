import FiniteCaps2

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000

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
end MO121687.FiniteGrid
