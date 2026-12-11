import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary22877
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[764]? = some 22877 ∧
    ordinaryCells[764]? = some 0xeedebd77ac01d7befb5db7afab1d75ebfef56d8ed07407d5bd75d76dd4ebc075a0d8dd7fd407da0fb5ebfabead1d13a9d075efaebaed6f7d7b51d76eda9bda3ed6d1b4c075df46ebaeedf5ed475dbb6a6f6bdf7a3af4776f5aed7af7aef5efef7bfec77f7dff6ffbd5a0f4747df56ebdbebab7ddbab5b33 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 22877 0xeedebd77ac01d7befb5db7afab1d75ebfef56d8ed07407d5bd75d76dd4ebc075a0d8dd7fd407da0fb5ebfabead1d13a9d075efaebaed6f7d7b51d76eda9bda3ed6d1b4c075df46ebaeedf5ed475dbb6a6f6bdf7a3af4776f5aed7af7aef5efef7bfec77f7dff6ffbd5a0f4747df56ebdbebab7ddbab5b33 = true := by decide +kernel

theorem closed : (searchMode 22877 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary22877
