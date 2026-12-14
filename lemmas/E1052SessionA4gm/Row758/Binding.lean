import PureNumericDefault

/-! Exact original literal and registered-table position for row758.
Original certificate authorship is unchanged; replay sess-20261214-0603-a4gm. -/
namespace E1052SessionA4gm.Row758

open WitegForest WitegNumericInstructions WitegRejectedCover

def cell : Nat := 0x3ae000e8ebaebac1ebb68375f56f51dafa800c603ebed5eedbbd5d6a75bb77fa8edbed5edf51d1eead7fdaffb6a3d5ffff5aed7575756df6803a000eedf5ff7fd51ea3f57d775f518ddf5b683a3df7d637dbbebbb76edf5dbb7d7f57ffdfffb6e0f51eaebea3777d5baeb7dbbea03ed75b75f5ff5ad6bd756df5bdaedb475b46ed5ddbbb7aeef77bdf568e003e8e8eadf51babeadeaeba00f5d77dd7df56003ea3d1bbebd5d7518c7a3d77d1efba0f6bbaef7daebb5d6ea3b5f6dad7d5f6d35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[232]? = some 9397 ∧
    ordinaryCells[232]? = some cell := by decide +kernel

end E1052SessionA4gm.Row758
