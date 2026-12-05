module

prelude
public import TwoMillionWords
public import DivisorBasis

@[expose] public section
namespace A154258.Bits.Cert2000000.Basis

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def group17 : List Nat := [773, 787, 797, 809, 811, 821, 823, 827]

theorem verified17 : group17.all (geometricTest P 2000000) = true := by decide +kernel

end A154258.Bits.Cert2000000.Basis

#print axioms A154258.Bits.Cert2000000.Basis.verified17
