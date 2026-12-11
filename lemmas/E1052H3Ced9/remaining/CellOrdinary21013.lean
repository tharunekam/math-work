import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21013
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[689]? = some 21013 ∧
    ordinaryCells[689]? = some 0x1e03efabb5bfad6fad7fd6b1bd775affb56eb5dafabb4001f55ddafad768ed75af55d6d1f56bdbdebbbddef7d5a37db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21013 0x1e03efabb5bfad6fad7fd6b1bd775affb56eb5dafabb4001f55ddafad768ed75af55d6d1f56bdbdebbbddef7d5a37db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 21013 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21013
