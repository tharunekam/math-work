import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary18701
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[597]? = some 18701 ∧
    ordinaryCells[597]? = some 0x1fdb5c077dfabadbaebd7feeadb1b7751d6d189d4ebdb5aeddbdb5defebfbfaef76f7bead1db5dedbab5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 18701 0x1fdb5c077dfabadbaebd7feeadb1b7751d6d189d4ebdb5aeddbdb5defebfbfaef76f7bead1db5dedbab5b2d = true := by decide +kernel

theorem closed : (searchMode 18701 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary18701
