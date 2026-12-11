import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12569
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[352]? = some 12569 ∧
    ordinaryCells[352]? = some 0x1dae0000000eb5f6b4076f7ed5d00007fd5f5e80003feafaf47768f7df6bfda80f6b77d47d75beaffd57d1f5d7df51f5aedd6ed740077dd6dd75d6efeb40780db6beaed7d6b6ebb5ff577af7d680eaebaeb471dd7dade8ebac7badbeba8fabffebd5ddbefb7aeef77bdf568ed7db6b5b35 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12569 0x1dae0000000eb5f6b4076f7ed5d00007fd5f5e80003feafaf47768f7df6bfda80f6b77d47d75beaffd57d1f5d7df51f5aedd6ed740077dd6dd75d6efeb40780db6beaed7d6b6ebb5ff577af7d680eaebaeb471dd7dade8ebac7badbeba8fabffebd5ddbefb7aeef77bdf568ed7db6b5b35 = true := by decide +kernel

theorem closed : (searchMode 12569 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12569
