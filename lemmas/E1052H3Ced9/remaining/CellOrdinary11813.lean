import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11813
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[319]? = some 11813 ∧
    ordinaryCells[319]? = some 0x1e26d49b5ebfb4075beebadbf5f56dbb475b46dedef5ddefbdf57501bedb5f56ed28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11813 0x1e26d49b5ebfb4075beebadbf5f56dbb475b46dedef5ddefbdf57501bedb5f56ed28 = true := by decide +kernel

theorem closed : (searchMode 11813 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11813
