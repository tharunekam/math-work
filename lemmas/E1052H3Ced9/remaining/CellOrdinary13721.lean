import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13721
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[405]? = some 13721 ∧
    ordinaryCells[405]? = some 0x1b803add07daeb75faeaebaffabb68003d758f6f5ef55f5776d741d6e8dd5ddbdebbbddef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13721 0x1b803add07daeb75faeaebaffabb68003d758f6f5ef55f5776d741d6e8dd5ddbdebbbddef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 13721 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13721
