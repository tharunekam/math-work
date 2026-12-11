import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary18797
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[602]? = some 18797 ∧
    ordinaryCells[602]? = some 0x78000377bef8f7df6fbfdeaf77df6fbd5ff6ac109b0636eaffffbfffeab01dd46ebbb1db1b6faedefbed5d5f5ebeaed076b68edb5d5ddbdebbbddef7d5a37db6b5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 18797 0x78000377bef8f7df6fbfdeaf77df6fbd5ff6ac109b0636eaffffbfffeab01dd46ebbb1db1b6faedefbed5d5f5ebeaed076b68edb5d5ddbdebbbddef7d5a37db6b5b29 = true := by decide +kernel

theorem closed : (searchMode 18797 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary18797
