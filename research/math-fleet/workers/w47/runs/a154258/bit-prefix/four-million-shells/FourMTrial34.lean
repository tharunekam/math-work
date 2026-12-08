module

prelude
public import FourMWords
public import DivisorBasis

@[expose] public section
namespace A154258.Bits.Cert4004000.Basis

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def group34 : List Nat := [1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811]

theorem verified34 : group34.all (geometricTest P 4004000) = true := by decide +kernel

end A154258.Bits.Cert4004000.Basis

#print axioms A154258.Bits.Cert4004000.Basis.verified34
