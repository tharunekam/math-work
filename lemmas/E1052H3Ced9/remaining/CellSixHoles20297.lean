import PureNumericDefault

namespace E1052H3Ced9.Remaining.SixHoles20297
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[61]? = some 20297 ∧
    sixHolesCells[61]? = some 0xfedae00fbeafb6b18eba31ddd6d8e8dbed5ff6a375ebea3b5d6eea0eb68ed006e3bdafebfaa31d7bdead76ec7fda8dd5bbdfd7f6ef76f7bead1db5dedbab5b37 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 20297 0xfedae00fbeafb6b18eba31ddd6d8e8dbed5ff6a375ebea3b5d6eea0eb68ed006e3bdafebfaa31d7bdead76ec7fda8dd5bbdfd7f6ef76f7bead1db5dedbab5b37 = true := by decide +kernel

theorem closed : (searchMode 20297 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.SixHoles20297
