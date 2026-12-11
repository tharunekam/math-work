import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary7993
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[179]? = some 7993 ∧
    ordinaryCells[179]? = some 0xf001efbeefdefdfbfffea3b7fbfeaedf7f7fd5d5a0000f401d06c1daefa8efbbfebea0f5df41dd77d7ec076bbebf6fdbb53ededdb5ffff7fffd56eb768f77fbfdffffffff5ffff7fffffffd5daed751b7b7bd777bef7d5a37db6b5b32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 7993 0xf001efbeefdefdfbfffea3b7fbfeaedf7f7fd5d5a0000f401d06c1daefa8efbbfebea0f5df41dd77d7ec076bbebf6fdbb53ededdb5ffff7fffd56eb768f77fbfdffffffff5ffff7fffffffd5daed751b7b7bd777bef7d5a37db6b5b32 = true := by decide +kernel

theorem closed : (searchMode 7993 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary7993
