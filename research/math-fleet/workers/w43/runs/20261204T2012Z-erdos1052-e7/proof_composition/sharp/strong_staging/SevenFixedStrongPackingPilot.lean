import SevenFixedStrongData
import SharpFixedPacking

/-! One exact, completed fixed-five subtree from the retained version-one prefix.
The original and Strong Boolean checkers independently verify the same packed
certificate. These are computational results; no full target is asserted. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
namespace SevenFixedStrongPackingPilot

def packed : Nat := 0x4019bc3a0d92079f00d0d3406053d314180b8ac7b70284a398c123bcb0b06fec4f2c27d2d65f02d4fdfcc0aaece8b
def certificate : SevenFixed.SharpCert :=
  (SevenFixed.Packing.decodePacked 5 4 64 [1048573, 524287, 249727, 8191, 4327, 1951, 1663, 541, 271, 127, 61, 47, 43, 31, 17, 13, 11, 7, 5, 23, 137, 547] 1048574 packed).1

theorem consumed : (SevenFixed.Packing.decodePacked 5 4 64 [1048573, 524287, 249727, 8191, 4327, 1951, 1663, 541, 271, 127, 61, 47, 43, 31, 17, 13, 11, 7, 5, 23, 137, 547] 1048574 packed).2 = 1 := by decide +kernel

theorem base_checked : SevenFixed.sharpCheck (anchor := 5) [] 64 [1048573, 524287, 249727, 8191, 4327, 1951, 1663, 541, 271, 127, 61, 47, 43, 31, 17, 13, 11, 7, 5, 23, 137, 547] 1048574 certificate = true := by decide +kernel

theorem strong_checked : SevenFixedStrong.sharpCheck (anchor := 5) [] 64 [1048573, 524287, 249727, 8191, 4327, 1951, 1663, 541, 271, 127, 61, 47, 43, 31, 17, 13, 11, 7, 5, 23, 137, 547] 1048574 certificate = true := by decide +kernel

end SevenFixedStrongPackingPilot
#print axioms SevenFixedStrongPackingPilot.consumed
#print axioms SevenFixedStrongPackingPilot.base_checked
#print axioms SevenFixedStrongPackingPilot.strong_checked
