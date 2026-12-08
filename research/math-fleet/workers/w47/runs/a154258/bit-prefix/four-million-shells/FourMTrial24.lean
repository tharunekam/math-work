module

prelude
public import FourMWords
public import DivisorBasis

@[expose] public section
namespace A154258.Bits.Cert4004000.Basis

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def group24 : List Nat := [1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223]

theorem verified24 : group24.all (geometricTest P 4004000) = true := by decide +kernel

end A154258.Bits.Cert4004000.Basis

#print axioms A154258.Bits.Cert4004000.Basis.verified24
