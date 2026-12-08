module

prelude
public import FourMWords

@[expose] public section
namespace A154258.Bits.Cert4004000.Basis

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem checked_cover :
  ((shiftedUnion P (rows.map Prod.fst) ||| (2^5-1)) &&& (2^(4004000+1)-1)) =
  2^(4004000+1)-1 := by decide +kernel

end A154258.Bits.Cert4004000.Basis

#print axioms A154258.Bits.Cert4004000.Basis.checked_cover
