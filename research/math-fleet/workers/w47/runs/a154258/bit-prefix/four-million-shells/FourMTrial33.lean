module

prelude
public import FourMWords
public import DivisorBasis

@[expose] public section
namespace A154258.Bits.Cert4004000.Basis

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def group33 : List Nat := [1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747]

theorem verified33 : group33.all (geometricTest P 4004000) = true := by decide +kernel

end A154258.Bits.Cert4004000.Basis

#print axioms A154258.Bits.Cert4004000.Basis.verified33
