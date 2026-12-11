import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19973
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[646]? = some 19973 ∧
    ordinaryCells[646]? = some 0x7ff7ff56fffbfab6f5ebbd600fbeaed6f57f5f5affb56eb1da03aed75febfed5bd46d3ddef475d776bdebbd7bfbdeffb1ffff55b7f7dff6ffbd5a0f47d6fbbebab5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19973 0x7ff7ff56fffbfab6f5ebbd600fbeaed6f57f5f5affb56eb1da03aed75febfed5bd46d3ddef475d776bdebbd7bfbdeffb1ffff55b7f7dff6ffbd5a0f47d6fbbebab5b2a = true := by decide +kernel

theorem closed : (searchMode 19973 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19973
