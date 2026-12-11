import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary9973
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[252]? = some 9973 ∧
    ordinaryCells[252]? = some 0x3fb6b803dad1d1befb4741df7df5f7defafab5fa03a3b1d8dd007ab063b46eef7affbff6add6e8fb5d7df575ddd47fdffff5dd7d5a376bfeadeb6f6f6ad76edd6ebbdfd7f6ef76f7bead1db5dedbab5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 9973 0x3fb6b803dad1d1befb4741df7df5f7defafab5fa03a3b1d8dd007ab063b46eef7affbff6add6e8fb5d7df575ddd47fdffff5dd7d5a376bfeadeb6f6f6ad76edd6ebbdfd7f6ef76f7bead1db5dedbab5b2d = true := by decide +kernel

theorem closed : (searchMode 9973 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary9973
