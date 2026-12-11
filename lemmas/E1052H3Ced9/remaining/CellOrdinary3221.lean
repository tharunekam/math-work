import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary3221
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[18]? = some 3221 ∧
    ordinaryCells[18]? = some 0x1e0003dbb7d5f68dd75d1d7db580ef41efa89effaeaddbaefd5ebeaed07fdbbafbead1df5b5d5ddbdebbbddef7d5a37db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 3221 0x1e0003dbb7d5f68dd75d1d7db580ef41efa89effaeaddbaefd5ebeaed07fdbbafbead1df5b5d5ddbdebbbddef7d5a37db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 3221 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary3221
