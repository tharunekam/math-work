import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary5413
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[85]? = some 5413 ∧
    ordinaryCells[85]? = some 0x1ef6bed603fbfabed6da93a3aebffed5d75a3da00eb747d5bef5af76ffb5afadf7adbdebdeedff6fb1efbbdf56836bdadfedbab5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 5413 0x1ef6bed603fbfabed6da93a3aebffed5d75a3da00eb747d5bef5af76ffb5afadf7adbdebdeedff6fb1efbbdf56836bdadfedbab5b28 = true := by decide +kernel

theorem closed : (searchMode 5413 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary5413
