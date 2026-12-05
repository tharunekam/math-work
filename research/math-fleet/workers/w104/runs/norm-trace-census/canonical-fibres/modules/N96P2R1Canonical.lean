import N96P2R1Anchor
namespace MathFleet.W104.OddFibres.N96P2R1
open MathFleet.W23.A401119 MathFleet.W104.PackedWitness OMA.S_oeis_a401119
theorem original_field_lower_bound : 8 ≤ diffUnif 96 39613476794222220742548783104 := by
  have h := canonical_lower_bound 96 32225184719722137277379226633 96 39613476794222220742548783104 42625672463920506760318065690 inputs inverse (by decide) (by decide) model original_row
  have hc : inputs.toFinset.card = 8 := by decide +kernel
  exact hc ▸ h
#print axioms original_field_lower_bound
end MathFleet.W104.OddFibres.N96P2R1
