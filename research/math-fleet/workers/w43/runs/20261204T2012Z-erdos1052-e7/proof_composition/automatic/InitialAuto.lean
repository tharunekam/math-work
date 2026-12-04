import AutomaticCutoff

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace SevenHigh.AutomaticCutoff.InitialAuto

def holes : List (List Nat × Nat) := [([5,23,137,547],6)]

def boundary := tree (boundaryCut SevenHighStrong.sharpOk 16) 16 holes 12 [23,137,547] 3
def grid := tree (gridCut SevenHighStrong.sharpOk 16) 16 holes 12 [23,137,547] 3

theorem boundary_checked :
    SevenHighStrong.sharpCheck holes 12 [23,137,547] 3 boundary = true := by decide +kernel

theorem grid_checked :
    SevenHighStrong.sharpCheck holes 12 [23,137,547] 3 grid = true := by decide +kernel

end SevenHigh.AutomaticCutoff.InitialAuto
#print axioms SevenHigh.AutomaticCutoff.InitialAuto.boundary_checked
#print axioms SevenHigh.AutomaticCutoff.InitialAuto.grid_checked
