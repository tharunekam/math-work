import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary4889
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[69]? = some 4889 ∧
    ordinaryCells[69]? = some 0x7f6d700746fbed75f575beb5d756f6b5ebfeffdababad76bea3d756dd6eea0eeeb6bfdff56eb68fa8ebbabd6b0fbeadf5fd7edab5dbb77db5defebfbfaef76f7bead1db5dedbab5b32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 4889 0x7f6d700746fbed75f575beb5d756f6b5ebfeffdababad76bea3d756dd6eea0eeeb6bfdff56eb68fa8ebbabd6b0fbeadf5fd7edab5dbb77db5defebfbfaef76f7bead1db5dedbab5b32 = true := by decide +kernel

theorem closed : (searchMode 4889 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary4889
