import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary9949
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[251]? = some 9949 ∧
    ordinaryCells[251]? = some 0x3fb6b80fb5d6dfaead80e8e8dff575ed76d6eba0fabaebd6ebb6fb51d6d183a03daf51ea37d5bdbdbdabb57fdffb6eedd760e8003ffed5a9f5fd1ebebffeb5831f56d1d01f51b5d6ffaeb6efb776fb7bfef6eefbd7f7f5fd6fb71baeb76bbbdf568fb6db6bededbab5b34 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 9949 0x3fb6b80fb5d6dfaead80e8e8dff575ed76d6eba0fabaebd6ebb6fb51d6d183a03daf51ea37d5bdbdbdabb57fdffb6eedd760e8003ffed5a9f5fd1ebebffeb5831f56d1d01f51b5d6ffaeb6efb776fb7bfef6eefbd7f7f5fd6fb71baeb76bbbdf568fb6db6bededbab5b34 = true := by decide +kernel

theorem closed : (searchMode 9949 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary9949
