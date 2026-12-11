import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary20357
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[663]? = some 20357 ∧
    ordinaryCells[663]? = some 0xeb800ec6ebbdf7d5ebaeebea301d7affbfeffb51baf4001837fd5be835ff56fa37da803aeb5fbaf6bbfdff7fdbfef577d4063afad6fabb5daeed6ddedd756dd7d5db683ed6d1daed5ddbbb7aeef77bdf568ed7db6b5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 20357 0xeb800ec6ebbdf7d5ebaeebea301d7affbfeffb51baf4001837fd5be835ff56fa37da803aeb5fbaf6bbfdff7fdbfef577d4063afad6fabb5daeed6ddedd756dd7d5db683ed6d1daed5ddbbb7aeef77bdf568ed7db6b5b2c = true := by decide +kernel

theorem closed : (searchMode 20357 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary20357
