import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary9857
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[249]? = some 9857 ∧
    ordinaryCells[249]? = some 0xf0007bfeea00d603bed5d1d77afaba3f56f6d6f6a0375af7f7fd5d7db5d41daeb5b683ead1dad8ed6debdfd7fffdffff55d5d6ed001febef5776d7fbfeaebdef6d751b7b7bd777bef7d5a37db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 9857 0xf0007bfeea00d603bed5d1d77afaba3f56f6d6f6a0375af7f7fd5d7db5d41daeb5b683ead1dad8ed6debdfd7fffdffff55d5d6ed001febef5776d7fbfeaebdef6d751b7b7bd777bef7d5a37db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 9857 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary9857
