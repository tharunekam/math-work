import FiniteGridSegments

namespace MO121687.FiniteGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem groupOK_15 : groupOK 15=true := by decide +kernel
theorem groupOK_16 : groupOK 16=true := by decide +kernel
theorem groupOK_17 : groupOK 17=true := by decide +kernel
theorem groupOK_18 : groupOK 18=true := by decide +kernel

end MO121687.FiniteGrid
