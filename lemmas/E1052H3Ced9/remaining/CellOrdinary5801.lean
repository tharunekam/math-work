import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary5801
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[97]? = some 5801 ∧
    ordinaryCells[97]? = some 0x371f4076ddd44f5f68ea0026ebaddebdd81d75dbab7dddf7f50007d56ffa8ffabbdabaf7503b7d7dabfeab5eb77dbfeffdabab180de837ad7fffdffff55b75ed76d1dada376aeededebbbddef7d5a3b5b1dafb6d6beaed36 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 5801 0x371f4076ddd44f5f68ea0026ebaddebdd81d75dbab7dddf7f50007d56ffa8ffabbdabaf7503b7d7dabfeab5eb77dbfeffdabab180de837ad7fffdffff55b75ed76d1dada376aeededebbbddef7d5a3b5b1dafb6d6beaed36 = true := by decide +kernel

theorem closed : (searchMode 5801 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary5801
