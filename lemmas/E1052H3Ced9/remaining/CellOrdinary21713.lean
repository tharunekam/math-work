import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21713
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[721]? = some 21713 ∧
    ordinaryCells[721]? = some 0x4febffaaf5b80faddafd5a3bab6f7b577b5df5bb7bfb680035da3ebb7aeb7d7efefea3aeb6edbd7df576ed7d5ea00f5debbd6bffefffbffed5bbb6f5fadfbf7affabeaf5f57683ed75bfdd6ebaf5effaffbff6adea3db6babdbdebbbc1dbda3d1d5e8dbfbdbeddef7d5a31eb6d6fb6edaeadd30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21713 0x4febffaaf5b80faddafd5a3bab6f7b577b5df5bb7bfb680035da3ebb7aeb7d7efefea3aeb6edbd7df576ed7d5ea00f5debbd6bffefffbffed5bbb6f5fadfbf7affabeaf5f57683ed75bfdd6ebaf5effaffbff6adea3db6babdbdebbbc1dbda3d1d5e8dbfbdbeddef7d5a31eb6d6fb6edaeadd30 = true := by decide +kernel

theorem closed : (searchMode 21713 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21713
