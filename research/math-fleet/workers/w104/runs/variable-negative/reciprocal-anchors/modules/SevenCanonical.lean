import SevenAnchor
namespace MathFleet.W104.DescentSeven
open MathFleet.W23.A401119 MathFleet.W104.PackedWitness OMA.S_oeis_a401119
theorem original_field_six : 6 ≤ diffUnif 46 70368735789062 := by
  have h := canonical_lower_bound 46 50420412151737 46 70368735789062 465879865898 inputs inverse (by decide) (by decide) model original_row
  have hc : inputs.toFinset.card = 6 := by decide +kernel
  exact hc ▸ h
#print axioms original_field_six
end MathFleet.W104.DescentSeven
