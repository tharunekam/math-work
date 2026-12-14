import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12437
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[348]? = some 12437 ∧
    ordinaryCells[348]? = some 0x3b5c07475f5bb1f6aedef575bd7eb7dfeb7d6debfb500006ffdffaaf1bbebfed5befda803ad1f51baebbeebf5a3edd475adf5b5f56bfebeb5bbbbffd40001efbedd5b7debf7507da3abb5d75ba803d1f57daf57aeadd6ebdb40758db7fd7fdaebb775d46ffbfd7abbb7df6f5ddeef7beaea0c76bedb5f56ed2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12437 0x3b5c07475f5bb1f6aedef575bd7eb7dfeb7d6debfb500006ffdffaaf1bbebfed5befda803ad1f51baebbeebf5a3edd475adf5b5f56bfebeb5bbbbffd40001efbedd5b7debf7507da3abb5d75ba803d1f57daf57aeadd6ebdb40758db7fd7fdaebb775d46ffbfd7abbb7df6f5ddeef7beaea0c76bedb5f56ed2d = true := by decide +kernel

theorem closed : (searchMode 12437 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12437
