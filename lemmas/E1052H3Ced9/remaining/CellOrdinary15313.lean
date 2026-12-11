import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15313
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[465]? = some 15313 ∧
    ordinaryCells[465]? = some 0x9b83edadebdedaebdfb5ff5476bbd68edbeb1efbadbd41db1dbabad75689d6bd7adbda7d6d7b7b6f6aeb6ddadb7ebd7feb5ef5eb7da03ed75b18d7aeadb768eb68dbdbdebbbc6b6ffffaaeedef5ddefbdf568c07db5bbdbef5d5ed7db7db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15313 0x9b83edadebdedaebdfb5ff5476bbd68edbeb1efbadbd41db1dbabad75689d6bd7adbda7d6d7b7b6f6aeb6ddadb7ebd7feb5ef5eb7da03ed75b18d7aeadb768eb68dbdbdebbbc6b6ffffaaeedef5ddefbdf568c07db5bbdbef5d5ed7db7db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 15313 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15313
