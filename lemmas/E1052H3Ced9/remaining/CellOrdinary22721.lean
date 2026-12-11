import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary22721
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[760]? = some 22721 ∧
    ordinaryCells[760]? = some 0x1fdb5c07daeb6f6b6bd756db6bbb475b460fa3ed63ac768dd6bbfd5aeddbadb1d5d6fbfafeddeedef7d5a3b6bedbab5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 22721 0x1fdb5c07daeb6f6b6bd756db6bbb475b460fa3ed63ac768dd6bbfd5aeddbadb1d5d6fbfafeddeedef7d5a3b6bedbab5b2e = true := by decide +kernel

theorem closed : (searchMode 22721 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary22721
