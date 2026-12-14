import PureNumericDefault

/-! Exact original literal and registered-table position for row696.
Original certificate authorship is unchanged; replay sess-20261214-0603-a4gm. -/
namespace E1052SessionA4gm.Row696

open WitegForest WitegNumericInstructions WitegRejectedCover

def cell : Nat := 0x1800902780378efdf9dfffc7fffbfffffffea3d47fdffff51835df7efdfaa000c1b1eb68edb7676ebbea3afefbedeaeeb5ebd7d56f580003adb40637bfe368c759efbfeaef7d5ffbfab430dd1d7d78dfffeffbfffeffbfffeffffd56d8ed01dada369eedef41bbfd63e3dedebfeaeaf7aefac7bd6d7bfbfdbdff63fdf7fdbfef5683d6fbbebab5b2f

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[594]? = some 18593 ∧
    ordinaryCells[594]? = some cell := by decide +kernel

end E1052SessionA4gm.Row696
