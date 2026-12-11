import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6857
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[141]? = some 6857 ∧
    ordinaryCells[141]? = some 0x1ef5ebbd63e800fb5defabada03a3a37af5d5bafb476d1ff7dfffeba8fada3757effad7bef526fafb6db7af7aef5efbdff63bbf7dff6ffbd5a3b07bef7abd75f56dbed6fbb756beaed2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6857 0x1ef5ebbd63e800fb5defabada03a3a37af5d5bafb476d1ff7dfffeba8fada3757effad7bef526fafb6db7af7aef5efbdff63bbf7dff6ffbd5a3b07bef7abd75f56dbed6fbb756beaed2c = true := by decide +kernel

theorem closed : (searchMode 6857 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6857
