import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10141
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[256]? = some 10141 ∧
    ordinaryCells[256]? = some 0xfedae000dd7575f7bbdf5075d06ee0efabedafaba8fb1b757fdff7fdff55baddaeed1d6d183ea3add6f5fd7f558ebdef56bb76ffb56dbbdfd7f6ef76f7bead1db5dedbab5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10141 0xfedae000dd7575f7bbdf5075d06ee0efabedafaba8fb1b757fdff7fdff55baddaeed1d6d183ea3add6f5fd7f558ebdef56bb76ffb56dbbdfd7f6ef76f7bead1db5dedbab5b2e = true := by decide +kernel

theorem closed : (searchMode 10141 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10141
