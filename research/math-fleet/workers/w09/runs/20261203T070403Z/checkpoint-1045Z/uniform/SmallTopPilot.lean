import SmallTop

namespace MO121687.TopBox
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem smallCheck_seven : smallCheck 7 = true := by decide +kernel

end MO121687.TopBox
