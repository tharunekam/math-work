import WCF16B2SparseCap
import PhysicalCases

namespace Packing33Pilot.PhysicalCases
open OMA.S_oeis_a214294 Packing33Pilot.Budget

theorem actual_caps_five {F : Family} (valid : IsPacking 33 F) :
    capsAtLeast (ofHoles (holes 33 F)) 5 :=
  caps_five (fun _ v => CapDP.Packed.WCF16B2.Sparse.upper_cap_bound v) valid

end Packing33Pilot.PhysicalCases
