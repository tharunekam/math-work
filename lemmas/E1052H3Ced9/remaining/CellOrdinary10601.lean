import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10601
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[275]? = some 10601 ∧
    ordinaryCells[275]? = some 0xf7b5f6b137580fb5d6dfaeadb1ed01d6d1b7dfb5af76ffb5beb7deb6f7af7bb7fdbec7beef7d5f6a03ab5ed6ff6dd5f56ed28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10601 0xf7b5f6b137580fb5d6dfaeadb1ed01d6d1b7dfb5af76ffb5beb7deb6f7af7bb7fdbec7beef7d5f6a03ab5ed6ff6dd5f56ed28 = true := by decide +kernel

theorem closed : (searchMode 10601 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10601
