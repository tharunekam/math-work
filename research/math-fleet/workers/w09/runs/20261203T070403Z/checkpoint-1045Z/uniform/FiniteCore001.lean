import FiniteCaps2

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
end MO121687.FiniteGrid
