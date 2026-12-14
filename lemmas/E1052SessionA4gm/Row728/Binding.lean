import PureNumericDefault

/-! Exact original literal and registered-table position for row728.
Original certificate authorship is unchanged; replay sess-20261214-0603-a4gm. -/
namespace E1052SessionA4gm.Row728

open WitegForest WitegNumericInstructions WitegRejectedCover

def cell : Nat := 0x1fdb5c007d7d7bfebba3eadf7df576beadf7aef5affbfeffb56dff6eb7d6bdaed63bdf5addb6edf6a3ada30001e8efbdac76b1badadafeac7df7d58c75feffaeb76ba893eb5bbdfabb577b6ec00068eba3d7756dda00ed1d7debef5adf7faff56bead135baef7d7dbdefaeeeff41d76b7a037d5d76b7ac1beadafafebd7fdaf5f6addf7dbdbbddefbd7f7f5fd6fb7756db7bdf568edb6bededbab5b2f

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[729]? = some 21893 ∧
    ordinaryCells[729]? = some cell := by decide +kernel

end E1052SessionA4gm.Row728
