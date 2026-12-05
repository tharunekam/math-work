module

prelude
public import BitWords1000000
public import DivisorBasis

@[expose] public section
namespace A154258.Bits.Cert1000000.Basis

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def group4 : List Nat := [137, 139, 149, 151, 157, 163, 167, 173]

theorem verified4 : group4.all (geometricTest P 1000000) = true := by decide +kernel

end A154258.Bits.Cert1000000.Basis

#print axioms A154258.Bits.Cert1000000.Basis.verified4
