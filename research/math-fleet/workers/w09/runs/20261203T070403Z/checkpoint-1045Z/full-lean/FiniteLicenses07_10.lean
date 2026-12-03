import FiniteGridSegments

namespace MO121687.FiniteGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem groupOK_7 : groupOK 7=true := by decide +kernel
theorem groupOK_8 : groupOK 8=true := by decide +kernel
theorem groupOK_9 : groupOK 9=true := by decide +kernel
theorem groupOK_10 : groupOK 10=true := by decide +kernel

end MO121687.FiniteGrid
