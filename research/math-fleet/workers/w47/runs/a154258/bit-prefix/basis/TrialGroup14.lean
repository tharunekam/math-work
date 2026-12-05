module

prelude
public import BitWords1000000
public import DivisorBasis

@[expose] public section
namespace A154258.Bits.Cert1000000.Basis

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def group14 : List Nat := [617, 619, 631, 641, 643, 647, 653, 659]

theorem verified14 : group14.all (geometricTest P 1000000) = true := by decide +kernel

end A154258.Bits.Cert1000000.Basis

#print axioms A154258.Bits.Cert1000000.Basis.verified14
