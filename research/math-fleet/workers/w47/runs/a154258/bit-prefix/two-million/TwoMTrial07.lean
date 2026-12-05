module

prelude
public import TwoMillionWords
public import DivisorBasis

@[expose] public section
namespace A154258.Bits.Cert2000000.Basis

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def group7 : List Nat := [269, 271, 277, 281, 283, 293, 307, 311]

theorem verified7 : group7.all (geometricTest P 2000000) = true := by decide +kernel

end A154258.Bits.Cert2000000.Basis

#print axioms A154258.Bits.Cert2000000.Basis.verified7
