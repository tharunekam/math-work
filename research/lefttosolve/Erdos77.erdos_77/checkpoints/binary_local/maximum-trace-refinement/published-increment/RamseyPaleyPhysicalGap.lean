import RamseyPaleyMaskPhysical
import RamseyPaleyPerfectHashExistence

namespace Erdos77PaleyMaskPhysical

/-- Unconditional exponential four-list advantage on the fixed actual Paley witness system. -/
theorem actual_all_lengths (s : Nat) : PhysicalGap s :=
  of_first_moment Erdos77PaleyPerfectHash.perfect_exists s

end Erdos77PaleyMaskPhysical
#print axioms Erdos77PaleyMaskPhysical.actual_all_lengths
