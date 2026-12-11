import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary9829
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[248]? = some 9829 ∧
    ordinaryCells[248]? = some 0x3ffbffabdb41daba8ced7dfd5baf5ebab7ac0075fbfabed01b7418c6eaed6ea3d5d75afffb56e8ebada3b6d01d6d1bab8f77bd1daeb5d7dbaed777aeeddaf7f7bdff60edbaeed77d5bbf7dff6ffbd5a0f44fb5fad76b757ddbebab5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 9829 0x3ffbffabdb41daba8ced7dfd5baf5ebab7ac0075fbfabed01b7418c6eaed6ea3d5d75afffb56e8ebada3b6d01d6d1bab8f77bd1daeb5d7dbaed777aeeddaf7f7bdff60edbaeed77d5bbf7dff6ffbd5a0f44fb5fad76b757ddbebab5b2d = true := by decide +kernel

theorem closed : (searchMode 9829 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary9829
