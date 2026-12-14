import PureNumericDefault

/-! Exact original literal and registered-table position for row691.
Original certificate authorship is unchanged; replay sess-20261214-0603-a4gm. -/
namespace E1052SessionA4gm.Row691

open WitegForest WitegNumericInstructions WitegRejectedCover

def cell : Nat := 0x10f5c0076a000eb400075aed077d5f5b407ebea3dabb5dd1df5dd5bb401b01b7575d7d7dab7076d75f56dd75f7d476a0fb56f57baf7ed7fd5dabdf75b5d7b5776fed001d7da3d7475f6d63a36b7aebab5b68fa31bbfebab75bb47fdbbafbead1b7b7bd777bdbafabd741d78ebd46d77afbd7f7aebdedef76ffb5f7bead18fb6ffdad756ed34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[581]? = some 18341 ∧
    ordinaryCells[581]? = some cell := by decide +kernel

end E1052SessionA4gm.Row691
