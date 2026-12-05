module

prelude
public import TwoMillionWords
public import DivisorBasis

@[expose] public section
namespace A154258.Bits.Cert2000000.Basis

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def group1 : List Nat := [23, 29, 31, 37, 41, 43, 47, 53]

theorem verified1 : group1.all (geometricTest P 2000000) = true := by decide +kernel

end A154258.Bits.Cert2000000.Basis

#print axioms A154258.Bits.Cert2000000.Basis.verified1
