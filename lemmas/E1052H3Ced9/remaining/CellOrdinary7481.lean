import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary7481
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[163]? = some 7481 ∧
    ordinaryCells[163]? = some 0x3c0180fd7bdda03d5bb4760fbdbeeb75ef75d75d76effefffa8e3fed5daef7d5fff7ffd756e0363ada0ffb5b1eebaf1bed6e8defd76b7777bf76efffffebfffffeffffffaadb768ffffbfffedef6bead1b7b7bd777bef7d5a37db6b5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 7481 0x3c0180fd7bdda03d5bb4760fbdbeeb75ef75d75d76effefffa8e3fed5daef7d5fff7ffd756e0363ada0ffb5b1eebaf1bed6e8defd76b7777bf76efffffebfffffeffffffaadb768ffffbfffedef6bead1b7b7bd777bef7d5a37db6b5b30 = true := by decide +kernel

theorem closed : (searchMode 7481 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary7481
