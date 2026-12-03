import FiniteCaps2

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000

theorem cert_0_2 : coreCheck r000 2 = true := by decide +kernel
theorem cert_0_3 : coreCheck r000 3 = true := by decide +kernel
theorem cert_0_4 : coreCheck r000 4 = true := by decide +kernel
theorem cert_0_5 : coreCheck r000 5 = true := by decide +kernel
theorem cert_0_6 : coreCheck r000 6 = true := by decide +kernel
theorem result_0 : CoreResult r000 := by
  refine ⟨caps_2,?_⟩
  intro d hd htop
  change d ≤ 6 at htop
  interval_cases d
  · exact cert_0_2
  · exact cert_0_3
  · exact cert_0_4
  · exact cert_0_5
  · exact cert_0_6
end MO121687.FiniteGrid
