module

prelude
public import TwoMillionWords
public import DivisorBasis

@[expose] public section
namespace A154258.Bits.Cert2000000.Basis

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def group11 : List Nat := [461, 463, 467, 479, 487, 491, 499, 503]

theorem verified11 : group11.all (geometricTest P 2000000) = true := by decide +kernel

end A154258.Bits.Cert2000000.Basis

#print axioms A154258.Bits.Cert2000000.Basis.verified11
