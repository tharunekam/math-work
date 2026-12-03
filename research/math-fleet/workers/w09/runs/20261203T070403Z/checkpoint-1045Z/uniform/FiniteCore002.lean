import FiniteCaps2

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000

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
end MO121687.FiniteGrid
