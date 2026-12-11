import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13997
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[416]? = some 13997 ∧
    ordinaryCells[416]? = some 0x1dae0000866eb0eb7d5f6b6fbeb419bafb5b76bd5fdfeda0fb4001f7d776fa8fbeaeb68003fd07fa3feafd7fdab7d5d7fd5eedf5ddf5a0ffbfebaebb5afa37effefffaeeaeeddeef6f5ddeef7beaffb51d7466d6e8ed7db6bef56ed2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13997 0x1dae0000866eb0eb7d5f6b6fbeb419bafb5b76bd5fdfeda0fb4001f7d776fa8fbeaeb68003fd07fa3feafd7fdab7d5d7fd5eedf5ddf5a0ffbfebaebb5afa37effefffaeeaeeddeef6f5ddeef7beaffb51d7466d6e8ed7db6bef56ed2a = true := by decide +kernel

theorem closed : (searchMode 13997 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13997
