import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary17981
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[562]? = some 17981 ∧
    ordinaryCells[562]? = some 0x1fdb5c07daeb6db475757aeadb1d6eea3ada31bb5da9f57b6b5dbb7475bbdfd7f7f5b7776f7bead1db5dedbab5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 17981 0x1fdb5c07daeb6db475757aeadb1d6eea3ada31bb5da9f57b6b5dbb7475bbdfd7f7f5b7776f7bead1db5dedbab5b2e = true := by decide +kernel

theorem closed : (searchMode 17981 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary17981
