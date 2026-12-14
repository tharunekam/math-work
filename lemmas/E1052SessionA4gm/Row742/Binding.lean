import PureNumericDefault

/-! Exact original literal and registered-table position for row742.
Original certificate authorship is unchanged; replay sess-20261214-0603-a4gm. -/
namespace E1052SessionA4gm.Row742

open WitegForest WitegNumericInstructions WitegRejectedCover

def cell : Nat := 0x1e00000eb01bd6c1baf47b7eef7f7fd475b58eb5e3df56eb47b476ed7db7b7b7d5ffff7fffdffff6a003ebd47b01f57af5efea3b471b6edeadbd01d5aebbd5ffff6afb5beb407abd7bfffbfffeffffbfffea8f5ffff7fffd57575a3edaffabb6800003a8ef56df475f5dd76800eb01db1bb5d6df501d6f57d07d775d75dbbbdea03afadd1d75d63ad6d7ad7bfeffbfed5ffaa3eaf5f575d6ffaffb5fdaeba83ef56bdbdebbbddef7d5a37db6b5b33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[73]? = some 4957 ∧
    ordinaryCells[73]? = some cell := by decide +kernel

end E1052SessionA4gm.Row742
