module

prelude
public import BitWords1000000
public import DivisorBasis

@[expose] public section
namespace A154258.Bits.Cert1000000.Basis

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def group3 : List Nat := [97, 101, 103, 107, 109, 113, 127, 131]

theorem verified3 : group3.all (geometricTest P 1000000) = true := by decide +kernel

end A154258.Bits.Cert1000000.Basis

#print axioms A154258.Bits.Cert1000000.Basis.verified3
