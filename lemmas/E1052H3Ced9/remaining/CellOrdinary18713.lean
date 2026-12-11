import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary18713
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[598]? = some 18713 ∧
    ordinaryCells[598]? = some 0x1fdb5c07fdff576f7d5d5d7680dd50dd7fffdffff55d758eb7750001b03bd001c0fdffff576b7462753af6d6bb76ddb5defebfbfaef76f7bead1db5dedbab5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 18713 0x1fdb5c07fdff576f7d5d5d7680dd50dd7fffdffff55d758eb7750001b03bd001c0fdffff576b7462753af6d6bb76ddb5defebfbfaef76f7bead1db5dedbab5b2c = true := by decide +kernel

theorem closed : (searchMode 18713 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary18713
