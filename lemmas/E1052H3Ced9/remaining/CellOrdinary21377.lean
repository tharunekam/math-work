import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21377
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[703]? = some 21377 ∧
    ordinaryCells[703]? = some 0x3fb6b80003a3b6babadf1fed75ff7abea0ebaf5ffff7fffed5f51d7476d1dadbfeffdaeefabebafabfeb47a3bd5aedd7d6ddbebabaddd407fdff6f575bea3bdf5a00f5eaed07aba3d77bb5debeb47d6c6eb7b6f7b7bf6aeaedd836bbd71f5f5ad7d7dabbdfd7f6ef76f7bead1db5dedbab5b34 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21377 0x3fb6b80003a3b6babadf1fed75ff7abea0ebaf5ffff7fffed5f51d7476d1dadbfeffdaeefabebafabfeb47a3bd5aedd7d6ddbebabaddd407fdff6f575bea3bdf5a00f5eaed07aba3d77bb5debeb47d6c6eb7b6f7b7bf6aeaedd836bbd71f5f5ad7d7dabbdfd7f6ef76f7bead1db5dedbab5b34 = true := by decide +kernel

theorem closed : (searchMode 21377 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21377
