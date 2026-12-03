import FiniteGridSegments

namespace MO121687.FiniteGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem groupOK_2 : groupOK 2=true := by decide +kernel
theorem groupOK_39 : groupOK 39=true := by decide +kernel

end MO121687.FiniteGrid
