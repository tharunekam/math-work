import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15161
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[459]? = some 15161 ∧
    ordinaryCells[459]? = some 0x7dad803bbedefa36f7d75f77beafb6b6ceefa3bbebabfeffbfed5b6ebb5ed1f6ed01efaeb7ddf5f56efbad6df41f501f47d75b5b6bb7beffab6f7d756dbeefab7ad75b475b46dd7bb75c1efabbb7bd7bddbfedddaf7ddefab46f6bfedbab5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15161 0x7dad803bbedefa36f7d75f77beafb6b6ceefa3bbebabfeffbfed5b6ebb5ed1f6ed01efaeb7ddf5f56efbad6df41f501f47d75b5b6bb7beffab6f7d756dbeefab7ad75b475b46dd7bb75c1efabbb7bd7bddbfedddaf7ddefab46f6bfedbab5b31 = true := by decide +kernel

theorem closed : (searchMode 15161 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15161
