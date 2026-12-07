prelude
import RamseyHashExistence
import RamseyPaleyMaskPhysical

namespace Erdos77PaleyMaskPhysical

/-- The unconditional physical four-list advantage, from a row-by-row
conditional-expectation construction for the separating hash columns. -/
theorem actual_all_lengths_greedy (s : Nat) : PhysicalGap s :=
  of_first_moment Erdos77HashConditional.perfect_exists s

end Erdos77PaleyMaskPhysical

#print axioms Erdos77PaleyMaskPhysical.actual_all_lengths_greedy
