import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary20089
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[650]? = some 20089 ∧
    ordinaryCells[650]? = some 0x1f6b6baebed1db6f506741fa80f407463eafeaf7a3f6eddafdfaaefef57f5ffd77d5bf6d5ba0003fd58eb758f7efdebbfdabb6d007daeeb63bd756dbb475d68dbdbeb6dd7add74183ab6b076edf475badbebaf5f7afb5f6bd7f6bbbd777debbbc13dadb77bf7bbdfeafb50018fb7db7d5deaeaed2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 20089 0x1f6b6baebed1db6f506741fa80f407463eafeaf7a3f6eddafdfaaefef57f5ffd77d5bf6d5ba0003fd58eb758f7efdebbfdabb6d007daeeb63bd756dbb475d68dbdbeb6dd7add74183ab6b076edf475badbebaf5f7afb5f6bd7f6bbbd777debbbc13dadb77bf7bbdfeafb50018fb7db7d5deaeaed2a = true := by decide +kernel

theorem closed : (searchMode 20089 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary20089
