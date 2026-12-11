import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary17321
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[537]? = some 17321 ∧
    ordinaryCells[537]? = some 0x3fb6b8003f5d680c759efb5dad7db5a3b1badd7fdeac1aed5e8ffff7fffdd5b63b5bba8ffffbdf56d1803ebfef7f7dfd57449f7d5ad6bb76e8fabbdfd7f7f5fd6fb776f7bead1db5dedbab5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 17321 0x3fb6b8003f5d680c759efb5dad7db5a3b1badd7fdeac1aed5e8ffff7fffdd5b63b5bba8ffffbdf56d1803ebfef7f7dfd57449f7d5ad6bb76e8fabbdfd7f7f5fd6fb776f7bead1db5dedbab5b30 = true := by decide +kernel

theorem closed : (searchMode 17321 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary17321
