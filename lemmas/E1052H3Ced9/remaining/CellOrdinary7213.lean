import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary7213
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[151]? = some 7213 ∧
    ordinaryCells[151]? = some 0x1e003efa8fb5d63df5a3ea3ea27aed76bd757d6daeb5da0ffb75d75ff6bad1b7b7bd777bef7d5a37db6b5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 7213 0x1e003efa8fb5d63df5a3ea3ea27aed76bd757d6daeb5da0ffb75d75ff6bad1b7b7bd777bef7d5a37db6b5b30 = true := by decide +kernel

theorem closed : (searchMode 7213 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary7213
