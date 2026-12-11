import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary5233
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[82]? = some 5233 ∧
    ordinaryCells[82]? = some 0x3dd001dbbbdbfa8fefeafb5ba8000ebbd603a3add1f5493d7ffdab75bb41d6ef7fd7fdaebb5d46dedef5ddefbdf57501bedb5f56ed2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 5233 0x3dd001dbbbdbfa8fefeafb5ba8000ebbd603a3add1f5493d7ffdab75bb41d6ef7fd7fdaebb5d46dedef5ddefbdf57501bedb5f56ed2f = true := by decide +kernel

theorem closed : (searchMode 5233 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary5233
