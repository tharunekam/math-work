import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary8737
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[207]? = some 8737 ∧
    ordinaryCells[207]? = some 0x7407dfdfdd07d6a3d6fbeebeffa8f5bd77a8febffab5ebd7ed5bd600fb5d6dfaeadb1da03ada369eedef4137dabbadb1beaebdebbb1b6ddfdfedeffb1fefbfedff7ab41eb7ddbebab5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 8737 0x7407dfdfdd07d6a3d6fbeebeffa8f5bd77a8febffab5ebd7ed5bd600fb5d6dfaeadb1da03ada369eedef4137dabbadb1beaebdebbb1b6ddfdfedeffb1fefbfedff7ab41eb7ddbebab5b2f = true := by decide +kernel

theorem closed : (searchMode 8737 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary8737
