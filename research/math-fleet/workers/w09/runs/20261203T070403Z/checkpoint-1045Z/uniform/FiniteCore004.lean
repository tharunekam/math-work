import FiniteCaps2

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000

theorem cert_4_2 : coreCheck r004 2 = true := by decide +kernel
theorem cert_4_3 : coreCheck r004 3 = true := by decide +kernel
theorem cert_4_4 : coreCheck r004 4 = true := by decide +kernel
theorem cert_4_5 : coreCheck r004 5 = true := by decide +kernel
theorem cert_4_6 : coreCheck r004 6 = true := by decide +kernel
theorem result_4 : CoreResult r004 := by
  refine ⟨caps_2,?_⟩
  intro d hd htop
  change d ≤ 6 at htop
  interval_cases d
  · exact cert_4_2
  · exact cert_4_3
  · exact cert_4_4
  · exact cert_4_5
  · exact cert_4_6
end MO121687.FiniteGrid
