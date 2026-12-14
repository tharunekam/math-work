import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6761
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[136]? = some 6761 ∧
    ordinaryCells[136]? = some 0x371f4007a26fabeb7ff7ffd5f6f7d5dafaa1fa3ebeb47beb7ebdff5ffffff7fffffd57d5d7debdaeda00003d00768f6bd7401bbd7afb1bafb77baeef7f5f6ef7eff5dfffffffeffffbfffffffffffffffebbfffdffffffff5ffffffff7fffffffffffffffeabb5bea376aeededebbbddef7d5a3b1dafb6d6beaed2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6761 0x371f4007a26fabeb7ff7ffd5f6f7d5dafaa1fa3ebeb47beb7ebdff5ffffff7fffffd57d5d7debdaeda00003d00768f6bd7401bbd7afb1bafb77baeef7f5f6ef7eff5dfffffffeffffbfffffffffffffffebbfffdffffffff5ffffffff7fffffffffffffffeabb5bea376aeededebbbddef7d5a3b1dafb6d6beaed2c = true := by decide +kernel

theorem closed : (searchMode 6761 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6761
