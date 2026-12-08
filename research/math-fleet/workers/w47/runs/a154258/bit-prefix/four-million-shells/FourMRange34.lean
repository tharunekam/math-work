module

prelude
public import FourMBasis

@[expose] public section
namespace A154258.Bits.Cert4004000.Basis

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem width34 : (List.range' 1088 32).all (widthTest 4004000) = true := by decide +kernel

theorem hit34 : (List.range' 1088 32).all hits = true := by decide +kernel

end A154258.Bits.Cert4004000.Basis

#print axioms A154258.Bits.Cert4004000.Basis.hit34
