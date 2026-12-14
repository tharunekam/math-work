import PureNumericDefault

/-! Exact original literal and registered-table position for row730.
Original certificate authorship is unchanged; replay sess-20261214-0603-a4gm. -/
namespace E1052SessionA4gm.Row730

open WitegForest WitegNumericInstructions WitegRejectedCover

def cell : Nat := 0x1ffdffd6ebffefeb75d5ef68df6beda0e3db6bd000075d76aed1b58df7ed7dabda03ed75b7ebab6c7b4075b46df7ad7bb7fdac1efa8d001f50183abbadfbd5a3aeb76df5d0180dd7ab6ebefbafb5f68383df57763adb6faebd7debed7dbbb7aeefbdfdafbd5ff6ac768ddea3dbed777b7bddbfedfadf7adbdebdeedff6fb7680f6bdbebed5efba7beef7bdf77fabed4001b5ed1baffb7fdb7fdbd5deaeaed30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[283]? = some 10853 ∧
    ordinaryCells[283]? = some cell := by decide +kernel

end E1052SessionA4gm.Row730
