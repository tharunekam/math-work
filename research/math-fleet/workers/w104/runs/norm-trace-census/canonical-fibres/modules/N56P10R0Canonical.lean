import N56P10R0Anchor
namespace MathFleet.W104.OddFibres.N56P10R0
open MathFleet.W23.A401119 MathFleet.W104.PackedWitness OMA.S_oeis_a401119
theorem original_field_lower_bound : 6 ≤ diffUnif 56 37154766052131074 := by
  have h := canonical_lower_bound 56 29278737992233761 56 37154766052131074 5763240644574114 inputs inverse (by decide) (by decide) model original_row
  have hc : inputs.toFinset.card = 6 := by decide +kernel
  exact hc ▸ h
#print axioms original_field_lower_bound
end MathFleet.W104.OddFibres.N56P10R0
