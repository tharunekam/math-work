import FiniteCaps2

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000

theorem cert_6_2 : coreCheck r006 2 = true := by decide +kernel
theorem cert_6_3 : coreCheck r006 3 = true := by decide +kernel
theorem cert_6_4 : coreCheck r006 4 = true := by decide +kernel
theorem cert_6_5 : coreCheck r006 5 = true := by decide +kernel
theorem cert_6_6 : coreCheck r006 6 = true := by decide +kernel
theorem result_6 : CoreResult r006 := by
  refine ⟨caps_2,?_⟩
  intro d hd htop
  change d ≤ 6 at htop
  interval_cases d
  · exact cert_6_2
  · exact cert_6_3
  · exact cert_6_4
  · exact cert_6_5
  · exact cert_6_6
end MO121687.FiniteGrid
