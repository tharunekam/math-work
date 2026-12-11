import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19577
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[630]? = some 19577 ∧
    ordinaryCells[630]? = some 0x27ae0cf6b1ed6c1e8036edadebdae8ede7b5ff507bb6b75ebfb401da37df7d5dafab7d75affbfeffb56dbb475b46dedef5dde27fb5b6f5d76bef7f6ddedf7bead18fb636daeadd28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19577 0x27ae0cf6b1ed6c1e8036edadebdae8ede7b5ff507bb6b75ebfb401da37df7d5dafab7d75affbfeffb56dbb475b46dedef5dde27fb5b6f5d76bef7f6ddedf7bead18fb636daeadd28 = true := by decide +kernel

theorem closed : (searchMode 19577 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19577
