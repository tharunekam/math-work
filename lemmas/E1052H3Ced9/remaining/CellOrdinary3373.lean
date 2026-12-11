import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary3373
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[23]? = some 3373 ∧
    ordinaryCells[23]? = some 0x3c01f7d5df77d5d6fbfba80f47a0c7a3efabeddb5d5f575bb47fbfabadf51b7b7bd777bef7d5a37db6b5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 3373 0x3c01f7d5df77d5d6fbfba80f47a0c7a3efabeddb5d5f575bb47fbfabadf51b7b7bd777bef7d5a37db6b5b2a = true := by decide +kernel

theorem closed : (searchMode 3373 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary3373
