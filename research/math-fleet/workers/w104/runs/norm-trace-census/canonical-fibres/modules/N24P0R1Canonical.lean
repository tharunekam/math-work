import N24P0R1Anchor
namespace MathFleet.W104.OddFibres.N24P0R1
open MathFleet.W23.A401119 MathFleet.W104.PackedWitness OMA.S_oeis_a401119
theorem original_field_lower_bound : 8 ≤ diffUnif 24 7862144 := by
  have h := canonical_lower_bound 24 6881965 24 7862144 7176030 inputs inverse (by decide) (by decide) model original_row
  have hc : inputs.toFinset.card = 8 := by decide +kernel
  exact hc ▸ h
#print axioms original_field_lower_bound
end MathFleet.W104.OddFibres.N24P0R1
