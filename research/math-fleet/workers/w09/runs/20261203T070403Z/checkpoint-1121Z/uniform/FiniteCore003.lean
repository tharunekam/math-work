import FiniteCaps2

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000

theorem cert_3_2 : coreCheck r003 2 = true := by decide +kernel
theorem cert_3_3 : coreCheck r003 3 = true := by decide +kernel
theorem cert_3_4 : coreCheck r003 4 = true := by decide +kernel
theorem cert_3_5 : coreCheck r003 5 = true := by decide +kernel
theorem cert_3_6 : coreCheck r003 6 = true := by decide +kernel
theorem result_3 : CoreResult r003 := by
  refine ⟨caps_2,?_⟩
  intro d hd htop
  change d ≤ 6 at htop
  interval_cases d
  · exact cert_3_2
  · exact cert_3_3
  · exact cert_3_4
  · exact cert_3_5
  · exact cert_3_6
end MO121687.FiniteGrid
