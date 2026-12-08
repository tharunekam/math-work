module

public import FourMWindowAllBits
set_option maxRecDepth 5000
set_option exponentiation.threshold 4004001
@[expose] public section
namespace A154258.Bits.Cert4004000.WindowCert
open A154258.Bits.Windows
theorem exact_mask :
    (((A154258.Bits.Multiplicity.marks P (rows.map Prod.fst)).three ||| (2^12-1)) &&& (2^(4004000+1)-1)) = 2^(4004000+1)-1 :=
  @global_mask P 4004000 12 (rows.map Prod.fst) all_bits
#print axioms exact_mask
end A154258.Bits.Cert4004000.WindowCert
