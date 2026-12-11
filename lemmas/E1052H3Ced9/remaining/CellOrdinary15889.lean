import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15889
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[487]? = some 15889 ∧
    ordinaryCells[487]? = some 0x3b5c01dafb68f475f5faf7dff68ffab747b6ebabaffbff6fabeadbbdf56db40768ed7fd53b44f7fc7fffbfebfffeffffdabeaebed7d6bd75daeeda3d7faf7bdaef5bea375bc75dfbf7ed75d5ddbb6dbefebfb77bb7bdf568ed7db6b5b32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15889 0x3b5c01dafb68f475f5faf7dff68ffab747b6ebabaffbff6fabeadbbdf56db40768ed7fd53b44f7fc7fffbfebfffeffffdabeaebed7d6bd75daeeda3d7faf7bdaef5bea375bc75dfbf7ed75d5ddbb6dbefebfb77bb7bdf568ed7db6b5b32 = true := by decide +kernel

theorem closed : (searchMode 15889 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15889
