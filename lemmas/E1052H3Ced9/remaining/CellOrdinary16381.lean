import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16381
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[504]? = some 16381 ∧
    ordinaryCells[504]? = some 0x1b75ddaed7d476eed7db5f576ebab7d007ed1db7576eed1375dafbea00ebbeaedda3bdf51daeed0637d7db5f7d4775775aebb775d41f5def5f5f6d6d75aed76edaffae802751d1f51f5def4637a375daf6bb5ddb5dfeffafb7fdab75ebeaed001d6ebb75bb7680e3bb1dbbde3fdff577ad68ed6bdbdebbbddef7d5a37db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16381 0x1b75ddaed7d476eed7db5f576ebab7d007ed1db7576eed1375dafbea00ebbeaedda3bdf51daeed0637d7db5f7d4775775aebb775d41f5def5f5f6d6d75aed76edaffae802751d1f51f5def4637a375daf6bb5ddb5dfeffafb7fdab75ebeaed001d6ebb75bb7680e3bb1dbbde3fdff577ad68ed6bdbdebbbddef7d5a37db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 16381 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16381
