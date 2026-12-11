import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12401
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[345]? = some 12401 ∧
    ordinaryCells[345]? = some 0x1e0fb5f6bc1ddfed1dd7debfb500063a377dd1d077d477577d5d7b5df77daea3f40189e0ddff5d7fdd7bfebeac060fd46eb757aebfeaeda0ffb775f56bae8febed46dedef5ddeef7beaea3ab1bedb5f56ed31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12401 0x1e0fb5f6bc1ddfed1dd7debfb500063a377dd1d077d477577d5d7b5df77daea3f40189e0ddff5d7fdd7bfebeac060fd46eb757aebfeaeda0ffb775f56bae8febed46dedef5ddeef7beaea3ab1bedb5f56ed31 = true := by decide +kernel

theorem closed : (searchMode 12401 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12401
