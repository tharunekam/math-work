import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary18461
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[588]? = some 18461 ∧
    ordinaryCells[588]? = some 0xf0001df7eaeb603f5ffbab076b6031daeaedd58efbf575faf5dfeaeda03ada3b6d1defaeb5d5ddbdebbbddef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 18461 0xf0001df7eaeb603f5ffbab076b6031daeaedd58efbf575faf5dfeaeda03ada3b6d1defaeb5d5ddbdebbbddef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 18461 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary18461
