import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary5077
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[77]? = some 5077 ∧
    ordinaryCells[77]? = some 0xf007df576b75afaeb5ff6aebb47d5d7beb41d6ffffb568fabeaeedf77aeef77bdf568ed7db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 5077 0xf007df576b75afaeb5ff6aebb47d5d7beb41d6ffffb568fabeaeedf77aeef77bdf568ed7db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 5077 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary5077
