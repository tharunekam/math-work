import AutomaticCutoff

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace SevenHigh.AutomaticCutoff.EightAuto

def start := [4831,2143,991,151,67,31,19,17,13,11,7,5,23,137,547]
def boundary := tree (boundaryCut SevenHighStrong.sharpOk 16) 16 [] 12 start 4832
def grid := tree (gridCut SevenHighStrong.sharpOk 16) 16 [] 12 start 4832

theorem boundary_checked :
    SevenHighStrong.sharpCheck [] 12 start 4832 boundary = true := by decide +kernel

theorem grid_checked :
    SevenHighStrong.sharpCheck [] 12 start 4832 grid = true := by decide +kernel

end SevenHigh.AutomaticCutoff.EightAuto
#print axioms SevenHigh.AutomaticCutoff.EightAuto.boundary_checked
#print axioms SevenHigh.AutomaticCutoff.EightAuto.grid_checked
