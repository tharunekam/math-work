import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21577
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[714]? = some 21577 ∧
    ordinaryCells[714]? = some 0xf007d638c6fb5fb501fd46d1c1d8eb6bfdbef51ec7defbfdbd763ead6dbbfbefa80ef7a3ac1d7ed7bd77dbddf7dbb47befbf7bfefb7fdeac1fb69eb6dd4768daeef68038c4d8e6f6fa8036bb77b47b00626c75f57edf51f7fdb1edd831edebdeeddfebfffeffffbfed5badda3ed6d1b7b7bd777bef7d5a37db6b5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21577 0xf007d638c6fb5fb501fd46d1c1d8eb6bfdbef51ec7defbfdbd763ead6dbbfbefa80ef7a3ac1d7ed7bd77dbddf7dbb47befbf7bfefb7fdeac1fb69eb6dd4768daeef68038c4d8e6f6fa8036bb77b47b00626c75f57edf51f7fdb1edd831edebdeeddfebfffeffffbfed5badda3ed6d1b7b7bd777bef7d5a37db6b5b30 = true := by decide +kernel

theorem closed : (searchMode 21577 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21577
