module

prelude
public import BitWords1000000
public import DivisorBasis

@[expose] public section
namespace A154258.Bits.Cert1000000.Basis

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def group20 : List Nat := [947, 953, 967, 971, 977, 983, 991, 997]

theorem verified20 : group20.all (geometricTest P 1000000) = true := by decide +kernel

end A154258.Bits.Cert1000000.Basis

#print axioms A154258.Bits.Cert1000000.Basis.verified20
