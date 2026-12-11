import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13001
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[373]? = some 13001 ∧
    ordinaryCells[373]? = some 0x3ed6c0004ebadff1bfdff5006fa037da3df5ed77beafab10ea9d75ffff7fffdffff7fffd56db7d7f5ebfeb7d5b7b4076bad1b75eedff6b75edef5ef76ffb7dbbdf77bead1f6bfedbab5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13001 0x3ed6c0004ebadff1bfdff5006fa037da3df5ed77beafab10ea9d75ffff7fffdffff7fffd56db7d7f5ebfeb7d5b7b4076bad1b75eedff6b75edef5ef76ffb7dbbdf77bead1f6bfedbab5b2c = true := by decide +kernel

theorem closed : (searchMode 13001 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13001
