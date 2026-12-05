module

prelude
public import BasisSmall

@[expose] public section
namespace A154258.Bits.Cert1000000.Basis

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem width23 : (List.range' 736 32).all (widthTest 1000000) = true := by decide +kernel

theorem hit23 : (List.range' 736 32).all hits = true := by decide +kernel


end A154258.Bits.Cert1000000.Basis

#print axioms A154258.Bits.Cert1000000.Basis.hit23
