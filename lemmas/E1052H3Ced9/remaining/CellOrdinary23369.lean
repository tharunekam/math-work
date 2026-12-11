import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23369
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[785]? = some 23369 ∧
    ordinaryCells[785]? = some 0x1ef5ebbd600fb5d6fabf5d5f5758ed0077fab6f5afd5fd6bea3b5edbdbda83deaeb7d46d03bf575daf7abfad7d5dbdabdf7a03beadd75ebdebbd7bfbdeffb1dfdf7fdbfef5683d1bb6b7ddbab5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23369 0x1ef5ebbd600fb5d6fabf5d5f5758ed0077fab6f5afd5fd6bea3b5edbdbda83deaeb7d46d03bf575daf7abfad7d5dbdabdf7a03beadd75ebdebbd7bfbdeffb1dfdf7fdbfef5683d1bb6b7ddbab5b2a = true := by decide +kernel

theorem closed : (searchMode 23369 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23369
