import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary18329
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[580]? = some 18329 ∧
    ordinaryCells[580]? = some 0x3f7ea31edf51d6f76deef576bd7aef5803ed75b1dd07576b5d75aeadb1da03ada369eef7a36d7d63df75b5ef5ddf6b6bdfdef7fd8ff7dff6ffbd5a0f5fbbebab5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 18329 0x3f7ea31edf51d6f76deef576bd7aef5803ed75b1dd07576b5d75aeadb1da03ada369eef7a36d7d63df75b5ef5ddf6b6bdfdef7fd8ff7dff6ffbd5a0f5fbbebab5b2e = true := by decide +kernel

theorem closed : (searchMode 18329 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary18329
