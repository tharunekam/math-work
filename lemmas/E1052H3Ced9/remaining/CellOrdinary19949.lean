import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19949
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[644]? = some 19949 ∧
    ordinaryCells[644]? = some 0x3ffbffab746ffefeadbd7aef5803efabb5bea3dba0eed6baeb5d5f5758ed0001c777feffbfedff7fdf575bea369eef7a3eb5d776bdebbd7bfbdeffb001badeda0ef6a3e8eb7b68fa375b7f7dff6ffbd5a0f47ebad6fbbebab5b32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19949 0x3ffbffab746ffefeadbd7aef5803efabb5bea3dba0eed6baeb5d5f5758ed0001c777feffbfedff7fdf575bea369eef7a3eb5d776bdebbd7bfbdeffb001badeda0ef6a3e8eb7b68fa375b7f7dff6ffbd5a0f47ebad6fbbebab5b32 = true := by decide +kernel

theorem closed : (searchMode 19949 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19949
