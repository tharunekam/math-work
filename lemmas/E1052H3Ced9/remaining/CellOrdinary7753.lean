import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary7753
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[172]? = some 7753 ∧
    ordinaryCells[172]? = some 0x3c007df576b747f5f5affb575ebfeaed01d6e8faf5f6bb58dbdbdebbbddef7d5a37db6b5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 7753 0x3c007df576b747f5f5affb575ebfeaed01d6e8faf5f6bb58dbdbdebbbddef7d5a37db6b5b2a = true := by decide +kernel

theorem closed : (searchMode 7753 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary7753
