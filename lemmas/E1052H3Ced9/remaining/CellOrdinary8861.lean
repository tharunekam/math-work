import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary8861
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[213]? = some 8861 ∧
    ordinaryCells[213]? = some 0x1b80003efabedaddad831baf5d7aeaffb56b7d77fabb68000cf4f1efabada3aeaeedef5ddeef7bead1d7db6b5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 8861 0x1b80003efabedaddad831baf5d7aeaffb56b7d77fabb68000cf4f1efabada3aeaeedef5ddeef7bead1d7db6b5b2b = true := by decide +kernel

theorem closed : (searchMode 8861 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary8861
