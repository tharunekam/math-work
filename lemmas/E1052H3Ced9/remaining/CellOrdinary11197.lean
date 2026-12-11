import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11197
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[298]? = some 11197 ∧
    ordinaryCells[298]? = some 0xf001d75ae9f5dff7fdff51dbd6ef77beafabd410d3aebfffeffffbfffeffffaadd6ed1f7d40007b58087add831b8dddefe6eef7ff831bbb9bbbf77fffffffaeffff7fffffffdffff7fffffffd56f51b7b7bd777bef7d5a37db6b5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11197 0xf001d75ae9f5dff7fdff51dbd6ef77beafabd410d3aebfffeffffbfffeffffaadd6ed1f7d40007b58087add831b8dddefe6eef7ff831bbb9bbbf77fffffffaeffff7fffffffdffff7fffffffd56f51b7b7bd777bef7d5a37db6b5b2c = true := by decide +kernel

theorem closed : (searchMode 11197 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11197
