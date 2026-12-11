import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary4733
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[64]? = some 4733 ∧
    ordinaryCells[64]? = some 0x7f6d701f6badbf5d5b63bba8eb68c4ea6f6b5dbb7b5defebfbfaef76f7bead1db5dedbab5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 4733 0x7f6d701f6badbf5d5b63bba8eb68c4ea6f6b5dbb7b5defebfbfaef76f7bead1db5dedbab5b2e = true := by decide +kernel

theorem closed : (searchMode 4733 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary4733
