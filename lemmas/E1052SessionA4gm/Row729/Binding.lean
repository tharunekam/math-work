import PureNumericDefault

/-! Exact original literal and registered-table position for row729.
Original certificate authorship is unchanged; replay sess-20261214-0603-a4gm. -/
namespace E1052SessionA4gm.Row729

open WitegForest WitegNumericInstructions WitegRejectedCover

def cell : Nat := 0x7df6bd7fd6b47daeeaed75ebb71fab5f5afbd5b7aebf7bfb6eeaef5dda0f53bb5defadafbeafd5f7ff7ff7ff57d5d4001b60e0ef1dbffea3d6fffa8e8fba83ad821f58fb7f57f7abadbb741d0637d63dfd77b575ed803feffabbb7beafbead8031368675d7fffdffff55b6ed1d7dad1b7b07d6b7adfb5da3eb5d6bd6fdaebd5fdfedbefbd7778ffabfeadf6fef7dfead1d76fb44ddadd7edbead76bed31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[165]? = some 7537 ∧
    ordinaryCells[165]? = some cell := by decide +kernel

end E1052SessionA4gm.Row729
