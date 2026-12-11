import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19997
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[648]? = some 19997 ∧
    ordinaryCells[648]? = some 0x1fdb47d7efd5fd5c01bb5f57b57d7b50001831d4efeb076b776000d6de8dddad8e0ed744d37b5daddd76ffaddbbf5fff7f5407df575b7ebfed5b6eb6daeeea3ada37475ededed5aeddbb77bfafedde09b583a24daffab75f6baefa0eebbfdfdfff7f5fff6bfb7b76f7bead1db47d5dedbaebaeaeadd2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19997 0x1fdb47d7efd5fd5c01bb5f57b57d7b50001831d4efeb076b776000d6de8dddad8e0ed744d37b5daddd76ffaddbbf5fff7f5407df575b7ebfed5b6eb6daeeea3ada37475ededed5aeddbb77bfafedde09b583a24daffab75f6baefa0eebbfdfdfff7f5fff6bfb7b76f7bead1db47d5dedbaebaeaeadd2d = true := by decide +kernel

theorem closed : (searchMode 19997 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19997
