import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6269
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[115]? = some 6269 ∧
    ordinaryCells[115]? = some 0x1e000ffa8ebed75d757df51da36d6bb6bedd1831d5d75a03ea31bbfeb7beba8df5f57683feddd7fd5a3b5bdbdebbbddef7d5a37db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6269 0x1e000ffa8ebed75d757df51da36d6bb6bedd1831d5d75a03ea31bbfeb7beba8df5f57683feddd7fd5a3b5bdbdebbbddef7d5a37db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 6269 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6269
