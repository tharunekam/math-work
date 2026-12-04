import Forced14Checked
import ForcedCornerPhysical

namespace CapDP.ForcedCornerPhysical
open OMA.S_oeis_a214294 Packing33Pilot

/-- Complete northwest 17×17 hole set for any registered packing with at most two holes there. -/
theorem northwest_four_pairs {F : Family} (v : IsPacking 33 F) (bound : (northwestHoles F).card≤2) :
    listed (northwestHoles F) :=
  original_corner v ⟨Forced14.initial,Forced14.layer,Forced14.terminal_empty⟩ bound

end CapDP.ForcedCornerPhysical
