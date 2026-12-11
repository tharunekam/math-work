import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15233
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[462]? = some 15233 ∧
    ordinaryCells[462]? = some 0xf0075d6b8f5df7eaf6bb5dafb5b8dd75add75d6ffbeffaffdd5b6ed1debead1b7b7bd777bef7d5a37db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15233 0xf0075d6b8f5df7eaf6bb5dafb5b8dd75add75d6ffbeffaffdd5b6ed1debead1b7b7bd777bef7d5a37db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 15233 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15233
