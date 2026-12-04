import SharpPacking

/-!
One source-derived packed subtree from the bounded SevenHigh pilot.
Its checker proof and opaque-child composition are local to this subtree.
No complete exponent-seven certificate is asserted by this module.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace SevenHigh.PackingPilot.Child0
open SevenHigh.Packing

def packed : Nat := 0x815dfb7eec757c780d85eece031f05e18272f420b01aaeb94db20b4f
def certificate : SharpCert := (decodePacked 4 64 [63463, 10333, 7933, 5503, 5167, 3967, 43, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547] 63464 packed).1

theorem consumed : (decodePacked 4 64 [63463, 10333, 7933, 5503, 5167, 3967, 43, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547] 63464 packed).2 = 1 := by
  decide +kernel

theorem checked : sharpCheck [] 64 [63463, 10333, 7933, 5503, 5167, 3967, 43, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547] 63464 certificate = true := by
  decide +kernel


end SevenHigh.PackingPilot.Child0

#print axioms SevenHigh.PackingPilot.Child0.consumed
#print axioms SevenHigh.PackingPilot.Child0.checked
