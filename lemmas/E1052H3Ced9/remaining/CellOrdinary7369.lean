import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary7369
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[159]? = some 7369 ∧
    ordinaryCells[159]? = some 0xed756debd475daf501d1d75bebfed7fdaebbbd1d75b7dafb5bd75fdfed47dafb5803efabadbf5ff6adbac7d6dd6ed6df5f6d01d6d1beafb7af76ffb41d7ab6eeb7d7fdbddf5f77af7bb7fdb8ddbdf77bead01ff6d1eb7d476d7b5f5fedbab5f5ed7ded28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 7369 0xed756debd475daf501d1d75bebfed7fdaebbbd1d75b7dafb5bd75fdfed47dafb5803efabadbf5ff6adbac7d6dd6ed6df5f6d01d6d1beafb7af76ffb41d7ab6eeb7d7fdbddf5f77af7bb7fdb8ddbdf77bead01ff6d1eb7d476d7b5f5fedbab5f5ed7ded28 = true := by decide +kernel

theorem closed : (searchMode 7369 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary7369
