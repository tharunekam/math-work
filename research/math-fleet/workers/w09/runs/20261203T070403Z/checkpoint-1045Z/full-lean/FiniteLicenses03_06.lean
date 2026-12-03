import FiniteGridSegments

namespace MO121687.FiniteGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem groupOK_3 : groupOK 3=true := by decide +kernel
theorem groupOK_4 : groupOK 4=true := by decide +kernel
theorem groupOK_5 : groupOK 5=true := by decide +kernel
theorem groupOK_6 : groupOK 6=true := by decide +kernel

end MO121687.FiniteGrid
