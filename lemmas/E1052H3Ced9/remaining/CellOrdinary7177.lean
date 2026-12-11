import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary7177
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[149]? = some 7177 ∧
    ordinaryCells[149]? = some 0xed7000001f501dac1f6b8efa0ed6ea3a8efa3be8efa36ff7fffd7575aefaefaefdfbfffffea034000001efab4007d1bd1f44003d6fad043df7dd7feaeb07ad1f41e8fa24f5d401bdff7dff577beafab7580df47d7d6bfeffffbffff55b1fad7faffabab63fdff5a3ada37d7fd7f5776dfefbfebd777beb7bdf568ed7db6b5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 7177 0xed7000001f501dac1f6b8efa0ed6ea3a8efa3be8efa36ff7fffd7575aefaefaefdfbfffffea034000001efab4007d1bd1f44003d6fad043df7dd7feaeb07ad1f41e8fa24f5d401bdff7dff577beafab7580df47d7d6bfeffffbffff55b1fad7faffabab63fdff5a3ada37d7fd7f5776dfefbfebd777beb7bdf568ed7db6b5b30 = true := by decide +kernel

theorem closed : (searchMode 7177 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary7177
