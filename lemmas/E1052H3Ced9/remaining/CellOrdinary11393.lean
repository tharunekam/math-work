import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11393
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[305]? = some 11393 ∧
    ordinaryCells[305]? = some 0x1e03bd6fbf575adfaffdd5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11393 0x1e03bd6fbf575adfaffdd5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 11393 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11393
