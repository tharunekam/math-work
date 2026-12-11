import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11953
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[324]? = some 11953 ∧
    ordinaryCells[324]? = some 0x1e003df7da3b5f7b7df7d7d5addbdabd007474600ed01d47faffbff6add6ed1ff6eebead1b7b7bd777bef7d5a37db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11953 0x1e003df7da3b5f7b7df7d7d5addbdabd007474600ed01d47faffbff6add6ed1ff6eebead1b7b7bd777bef7d5a37db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 11953 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11953
