import N56P11R1Anchor
namespace MathFleet.W104.OddFibres.N56P11R1
open MathFleet.W23.A401119 MathFleet.W104.PackedWitness OMA.S_oeis_a401119
theorem original_field_lower_bound : 6 ≤ diffUnif 56 12198692055771734 := by
  have h := canonical_lower_bound 56 29278737992233761 56 12198692055771734 5466340064648198 inputs inverse (by decide) (by decide) model original_row
  have hc : inputs.toFinset.card = 6 := by decide +kernel
  exact hc ▸ h
#print axioms original_field_lower_bound
end MathFleet.W104.OddFibres.N56P11R1
