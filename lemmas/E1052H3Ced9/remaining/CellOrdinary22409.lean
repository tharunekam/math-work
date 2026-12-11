import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary22409
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[750]? = some 22409 ∧
    ordinaryCells[750]? = some 0x7803feffabbdf568c741d7476bad7fffdffff546fafabb41dada3b5bdbdebbbddef7d5a37db6b5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 22409 0x7803feffabbdf568c741d7476bad7fffdffff546fafabb41dada3b5bdbdebbbddef7d5a37db6b5b2c = true := by decide +kernel

theorem closed : (searchMode 22409 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary22409
