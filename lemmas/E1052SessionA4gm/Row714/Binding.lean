import PureNumericDefault

/-! Exact original literal and registered-table position for row714.
Original certificate authorship is unchanged; replay sess-20261214-0603-a4gm. -/
namespace E1052SessionA4gm.Row714

open WitegForest WitegNumericInstructions WitegRejectedCover

def cell : Nat := 0x1e00ffab5df5c7bdf7ed1db5afbd7d68ed6baeb7dafb74007daebadd6df51bab7d75d6bd756b7d5da00da75a36d75dbb6b75001d60eb6df406fafb56eadf57db40001027809cff7fffd4013c001ebb5be8f5beb8ed6ef137effafd7f1d75ebdff7fdff6aeb00741b475d835a3aec75dbb75dfffeeffff7fffd56fa8fabeaeedf77aeef77bdf568ead7ffabab7475f6dad7d5f6d30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[227]? = some 9277 ∧
    ordinaryCells[227]? = some cell := by decide +kernel

end E1052SessionA4gm.Row714
