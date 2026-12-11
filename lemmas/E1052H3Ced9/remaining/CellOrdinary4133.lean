import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary4133
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[44]? = some 4133 ∧
    ordinaryCells[44]? = some 0x1dae003ef7d75ff6edd77abefbbebed5d580c631b5dda304df7dafab5aeed1d776faaffbfeab076eedf57df5d5af41df5a3b5db6beaedb41dada3b6eb6bfedd5776eddb7aeef77bdf568ed7db6b5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 4133 0x1dae003ef7d75ff6edd77abefbbebed5d580c631b5dda304df7dafab5aeed1d776faaffbfeab076eedf57df5d5af41df5a3b5db6beaedb41dada3b6eb6bfedd5776eddb7aeef77bdf568ed7db6b5b30 = true := by decide +kernel

theorem closed : (searchMode 4133 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary4133
