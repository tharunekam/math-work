import N56P4R1Anchor
namespace MathFleet.W104.OddFibres.N56P4R1
open MathFleet.W23.A401119 MathFleet.W104.PackedWitness OMA.S_oeis_a401119
theorem original_field_lower_bound : 14 ≤ diffUnif 56 36020000791691264 := by
  have h := canonical_lower_bound 56 34474534303424759 56 36020000791691264 40713391547416245 inputs inverse (by decide) (by decide) model original_row
  have hc : inputs.toFinset.card = 14 := by decide +kernel
  exact hc ▸ h
#print axioms original_field_lower_bound
end MathFleet.W104.OddFibres.N56P4R1
