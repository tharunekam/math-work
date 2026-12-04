import SharpPacking

/-!
One source-derived packed subtree from the bounded SevenHigh pilot.
Its checker proof and opaque-child composition are local to this subtree.
No complete exponent-seven certificate is asserted by this module.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace SevenHigh.PackingPilot.Root
open SevenHigh.Packing

def packed : Nat := 0x151a928bc0a27a7
def certificate : SharpCert := (decodePacked 4 64 [7933, 5503, 5167, 3967, 43, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547] 7934 packed).1

theorem consumed : (decodePacked 4 64 [7933, 5503, 5167, 3967, 43, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547] 7934 packed).2 = 1 := by
  decide +kernel

theorem checked : sharpCheck [([63463, 10333, 7933, 5503, 5167, 3967, 43, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547], 63464), ([131071, 10333, 7933, 5503, 5167, 3967, 43, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547], 131072)] 64 [7933, 5503, 5167, 3967, 43, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547] 7934 certificate = true := by
  decide +kernel


end SevenHigh.PackingPilot.Root

#print axioms SevenHigh.PackingPilot.Root.consumed
#print axioms SevenHigh.PackingPilot.Root.checked
