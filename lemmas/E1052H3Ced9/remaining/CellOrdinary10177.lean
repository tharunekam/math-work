import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10177
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[258]? = some 10177 ∧
    ordinaryCells[258]? = some 0x1e3dbdbedf7bed0001bbb7d41f6baed751d7e8ebadf5d5badda27fbfffe809eeff5ff6bbd77fbfeaea36f6f7aeef7defab47768df6dad7d5f6d29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10177 0x1e3dbdbedf7bed0001bbb7d41f6baed751d7e8ebadf5d5badda27fbfffe809eeff5ff6bbd77fbfeaea36f6f7aeef7defab47768df6dad7d5f6d29 = true := by decide +kernel

theorem closed : (searchMode 10177 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10177
