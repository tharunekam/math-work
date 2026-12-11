import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11833
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[321]? = some 11833 ∧
    ordinaryCells[321]? = some 0x780037fd7f7fd41035ff56dadefaf6fa836bb6d6dd7fdbef7fd751a21fa3f5a000009e800027a3fea000c7a3feba8068dd1ff5d7affffbfffea8dd5ebeaed01d6ff5feffffaffffb76beaea3b5bdbdebbbddef7d5a37db6b5b37 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11833 0x780037fd7f7fd41035ff56dadefaf6fa836bb6d6dd7fdbef7fd751a21fa3f5a000009e800027a3fea000c7a3feba8068dd1ff5d7affffbfffea8dd5ebeaed01d6ff5feffffaffffb76beaea3b5bdbdebbbddef7d5a37db6b5b37 = true := by decide +kernel

theorem closed : (searchMode 11833 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11833
