import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary8053
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[181]? = some 8053 ∧
    ordinaryCells[181]? = some 0x6e0003ddb7d47d5bdf507adebf75d756d007df51f6bada003fa8fe8fa8efbafeb75f5f5affb56ebfeaed00075d6eb6dd6db76dbdaeddb77aea3fedd75d68dd5ddbdebbbddef7d5a37db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 8053 0x6e0003ddb7d47d5bdf507adebf75d756d007df51f6bada003fa8fe8fa8efbafeb75f5f5affb56ebfeaed00075d6eb6dd6db76dbdaeddb77aea3fedd75d68dd5ddbdebbbddef7d5a37db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 8053 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary8053
