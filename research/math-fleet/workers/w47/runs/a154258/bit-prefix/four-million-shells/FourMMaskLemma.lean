module

public import FourMWindowAll

set_option maxRecDepth 8000
set_option exponentiation.threshold 4004001
set_option maxHeartbeats 0

@[expose] public section
namespace A154258.Bits.Cert4004000.Basis
open A154258.Bits.Multiplicity

theorem three_mask :
    (((marks P (rows.map Prod.fst)).three ||| (2^12-1)) &&& (2^(4004000+1)-1)) =
      2^(4004000+1)-1 :=
  WindowCert.exact_mask

#print axioms three_mask
end A154258.Bits.Cert4004000.Basis
