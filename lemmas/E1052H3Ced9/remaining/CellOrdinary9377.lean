import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary9377
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[231]? = some 9377 ∧
    ordinaryCells[231]? = some 0x76b8003efabb5837d6bbaeb5ff6a03a3bdedabad7db5f57db6bdf5a0fabada3ef57dfbf7af5776fbefaf5eddeef7beaffb501dafb6d7df756ed2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 9377 0x76b8003efabb5837d6bbaeb5ff6a03a3bdedabad7db5f57db6bdf5a0fabada3ef57dfbf7af5776fbefaf5eddeef7beaffb501dafb6d7df756ed2d = true := by decide +kernel

theorem closed : (searchMode 9377 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary9377
