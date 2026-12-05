module

prelude
public import BitWords1000000
public import DivisorBasis

@[expose] public section
namespace A154258.Bits.Cert1000000.Basis

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def group15 : List Nat := [661, 673, 677, 683, 691, 701, 709, 719]

theorem verified15 : group15.all (geometricTest P 1000000) = true := by decide +kernel

end A154258.Bits.Cert1000000.Basis

#print axioms A154258.Bits.Cert1000000.Basis.verified15
