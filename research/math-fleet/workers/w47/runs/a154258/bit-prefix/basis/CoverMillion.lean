module

prelude
public import BitWords1000000

@[expose] public section
namespace A154258.Bits.Cert1000000.Basis

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem checked_cover :
  ((shiftedUnion P (rows.map Prod.fst) ||| (2^5-1)) &&& (2^(1000000+1)-1)) =
  2^(1000000+1)-1 := by decide +kernel

end A154258.Bits.Cert1000000.Basis

#print axioms A154258.Bits.Cert1000000.Basis.checked_cover
