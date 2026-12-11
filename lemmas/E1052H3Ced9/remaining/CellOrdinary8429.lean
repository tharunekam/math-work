import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary8429
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[195]? = some 8429 ∧
    ordinaryCells[195]? = some 0x76b800003aed1bb6eddea0eb41dadaeaed76ed6ebbdf51d68eebb75dbbafbebabfeffaeefbd583375ebb501d7680ebb46ebb763aeddbbd77befb7d75bbbdeffbfeffaadb75b7beb47fdefabead1befdfbd7abbb7df7d7af6ef77bdf568ed7db6b5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 8429 0x76b800003aed1bb6eddea0eb41dadaeaed76ed6ebbdf51d68eebb75dbbafbebabfeffaeefbd583375ebb501d7680ebb46ebb763aeddbbd77befb7d75bbbdeffbfeffaadb75b7beb47fdefabead1befdfbd7abbb7df7d7af6ef77bdf568ed7db6b5b2c = true := by decide +kernel

theorem closed : (searchMode 8429 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary8429
