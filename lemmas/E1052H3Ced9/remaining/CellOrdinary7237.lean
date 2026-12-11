import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary7237
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[153]? = some 7237 ∧
    ordinaryCells[153]? = some 0xed700747d18debebebebedadfffffffff57da83feffabadf57ebfffed5f575beda0f7abadf51bfebd5ddbefb7aeef77bdf568ed7db6b5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 7237 0xed700747d18debebebebedadfffffffff57da83feffabadf57ebfffed5f575beda0f7abadf51bfebd5ddbefb7aeef77bdf568ed7db6b5b2b = true := by decide +kernel

theorem closed : (searchMode 7237 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary7237
