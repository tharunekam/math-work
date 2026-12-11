import PureNumericDefault

namespace E1052H3Ced9.Remaining.SixHoles6553
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[20]? = some 6553 ∧
    sixHolesCells[20]? = some 0xf000063ad76b6bfdff5007fd6beaebaec7576e80c60876f575afb46db5dbbe80c01d58eadf6b1eb7d5b7beb77adbdf500d4757fb5aebaec6bb75ddbdf76bb6f7d7b7d5d58307476c75bf40063d1db7d5b7ebfeabfffeffffaadd6ffabb41daed6bfed68dbdbdebbbddef7d5a37db6b5b38 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 6553 0xf000063ad76b6bfdff5007fd6beaebaec7576e80c60876f575afb46db5dbbe80c01d58eadf6b1eb7d5b7beb77adbdf500d4757fb5aebaec6bb75ddbdf76bb6f7d7b7d5d58307476c75bf40063d1db7d5b7ebfeabfffeffffaadd6ffabb41daed6bfed68dbdbdebbbddef7d5a37db6b5b38 = true := by decide +kernel

theorem closed : (searchMode 6553 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.SixHoles6553
