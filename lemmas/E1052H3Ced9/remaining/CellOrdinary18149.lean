import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary18149
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[571]? = some 18149 ∧
    ordinaryCells[571]? = some 0xfdefd4001ff5fa3776b463eafab7ebfeeaefd7ff5df576edaeebf7eb5bd600fb5d6dfaead8eb6d1db680eb68ddab8dddb7b7a0d7d7da3f76bbbb5f6bbb7aedba3ed76d7daf5dfdfedeffb1d5dfbef7fdbfef5683baed7ddbebab5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 18149 0xfdefd4001ff5fa3776b463eafab7ebfeeaefd7ff5df576edaeebf7eb5bd600fb5d6dfaead8eb6d1db680eb68ddab8dddb7b7a0d7d7da3f76bbbb5f6bbb7aedba3ed76d7daf5dfdfedeffb1d5dfbef7fdbfef5683baed7ddbebab5b29 = true := by decide +kernel

theorem closed : (searchMode 18149 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary18149
