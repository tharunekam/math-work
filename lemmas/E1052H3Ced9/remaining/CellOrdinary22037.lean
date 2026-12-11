import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary22037
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[736]? = some 22037 ∧
    ordinaryCells[736]? = some 0x78000eb5df7b35efbbeff506ed6fbbf7b7d5d5821d43aebfffeffffaadd7afabb41dada3b6babdbdebbbddef7d5a37db6b5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 22037 0x78000eb5df7b35efbbeff506ed6fbbf7b7d5d5821d43aebfffeffffaadd7afabb41dada3b6babdbdebbbddef7d5a37db6b5b2c = true := by decide +kernel

theorem closed : (searchMode 22037 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary22037
