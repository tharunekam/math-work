import FiniteCaps2

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000

theorem cert_5_2 : coreCheck r005 2 = true := by decide +kernel
theorem cert_5_3 : coreCheck r005 3 = true := by decide +kernel
theorem cert_5_4 : coreCheck r005 4 = true := by decide +kernel
theorem cert_5_5 : coreCheck r005 5 = true := by decide +kernel
theorem cert_5_6 : coreCheck r005 6 = true := by decide +kernel
theorem result_5 : CoreResult r005 := by
  refine ⟨caps_2,?_⟩
  intro d hd htop
  change d ≤ 6 at htop
  interval_cases d
  · exact cert_5_2
  · exact cert_5_3
  · exact cert_5_4
  · exact cert_5_5
  · exact cert_5_6
end MO121687.FiniteGrid
