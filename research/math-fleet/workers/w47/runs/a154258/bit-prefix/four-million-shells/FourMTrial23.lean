module

prelude
public import FourMWords
public import DivisorBasis

@[expose] public section
namespace A154258.Bits.Cert4004000.Basis

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def group23 : List Nat := [1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163]

theorem verified23 : group23.all (geometricTest P 4004000) = true := by decide +kernel

end A154258.Bits.Cert4004000.Basis

#print axioms A154258.Bits.Cert4004000.Basis.verified23
