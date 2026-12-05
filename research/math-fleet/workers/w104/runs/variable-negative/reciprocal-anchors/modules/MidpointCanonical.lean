import MidpointAnchor
namespace MathFleet.W104.DescentMidpoint
open MathFleet.W23.A401119 MathFleet.W104.PackedWitness OMA.S_oeis_a401119
theorem original_field_six : 6 ≤ diffUnif 82 4835703278456317679763454 := by
  have h := canonical_lower_bound 82 3659963153404022730725747 82 4835703278456317679763454 512987031336243046447809 inputs inverse (by decide) (by decide) model original_row
  have hc : inputs.toFinset.card = 6 := by decide +kernel
  exact hc ▸ h
#print axioms original_field_six
end MathFleet.W104.DescentMidpoint
