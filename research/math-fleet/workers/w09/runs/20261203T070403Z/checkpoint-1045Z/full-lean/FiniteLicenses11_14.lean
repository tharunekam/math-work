import FiniteGridSegments

namespace MO121687.FiniteGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem groupOK_11 : groupOK 11=true := by decide +kernel
theorem groupOK_12 : groupOK 12=true := by decide +kernel
theorem groupOK_13 : groupOK 13=true := by decide +kernel
theorem groupOK_14 : groupOK 14=true := by decide +kernel

end MO121687.FiniteGrid
