import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary2741
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[4]? = some 2741 ∧
    ordinaryCells[4]? = some 0x780eff7fd5defabfffed5bf6f6d7fffdffff55b6ed1d6d1b7b7bd777bef7d5a37db6b5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 2741 0x780eff7fd5defabfffed5bf6f6d7fffdffff55b6ed1d6d1b7b7bd777bef7d5a37db6b5b29 = true := by decide +kernel

theorem closed : (searchMode 2741 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary2741
