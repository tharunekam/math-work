import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary8269
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[189]? = some 8269 ∧
    ordinaryCells[189]? = some 0x1e003efa8ed637b77eea0c6ebad7fda8e36dbdd5f5a03d5bdf5d46f7f51d1daea0fabbbda37ad6f6d76afabeda003aeaeaf57af5aff1feffabadf51beaeedf77aeef77bdf568ed7db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 8269 0x1e003efa8ed637b77eea0c6ebad7fda8e36dbdd5f5a03d5bdf5d46f7f51d1daea0fabbbda37ad6f6d76afabeda003aeaeaf57af5aff1feffabadf51beaeedf77aeef77bdf568ed7db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 8269 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary8269
