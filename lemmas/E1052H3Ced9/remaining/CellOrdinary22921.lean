import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary22921
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[766]? = some 22921 ∧
    ordinaryCells[766]? = some 0xf1ef7407b577b5d7b6b7b576befea03feffabadbf5ffff7fffd56dbb475b46dedef5ddefbdf57501bedb5f56ed27 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 22921 0xf1ef7407b577b5d7b6b7b576befea03feffabadbf5ffff7fffd56dbb475b46dedef5ddefbdf57501bedb5f56ed27 = true := by decide +kernel

theorem closed : (searchMode 22921 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary22921
