module

prelude
public import TwoMBasis

@[expose] public section
namespace A154258.Bits.Cert2000000.Basis

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem width37 : (List.range' 1184 32).all (widthTest 2000000) = true := by decide +kernel

theorem hit37 : (List.range' 1184 32).all hits = true := by decide +kernel


end A154258.Bits.Cert2000000.Basis

#print axioms A154258.Bits.Cert2000000.Basis.hit37
