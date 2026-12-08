module

prelude
public import FourMWords
public import DivisorBasis

@[expose] public section
namespace A154258.Bits.Cert4004000.Basis

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def group32 : List Nat := [1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693]

theorem verified32 : group32.all (geometricTest P 4004000) = true := by decide +kernel

end A154258.Bits.Cert4004000.Basis

#print axioms A154258.Bits.Cert4004000.Basis.verified32
