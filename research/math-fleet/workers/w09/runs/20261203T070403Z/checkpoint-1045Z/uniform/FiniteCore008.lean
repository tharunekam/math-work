import FiniteCaps2

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000

theorem cert_8_2 : coreCheck r008 2 = true := by decide +kernel
theorem cert_8_3 : coreCheck r008 3 = true := by decide +kernel
theorem cert_8_4 : coreCheck r008 4 = true := by decide +kernel
theorem cert_8_5 : coreCheck r008 5 = true := by decide +kernel
theorem cert_8_6 : coreCheck r008 6 = true := by decide +kernel
theorem result_8 : CoreResult r008 := by
  refine ⟨caps_2,?_⟩
  intro d hd htop
  change d ≤ 6 at htop
  interval_cases d
  · exact cert_8_2
  · exact cert_8_3
  · exact cert_8_4
  · exact cert_8_5
  · exact cert_8_6
end MO121687.FiniteGrid
