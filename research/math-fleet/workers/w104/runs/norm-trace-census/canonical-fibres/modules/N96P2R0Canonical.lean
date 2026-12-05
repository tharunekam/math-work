import N96P2R0Anchor
namespace MathFleet.W104.OddFibres.N96P2R0
open MathFleet.W23.A401119 MathFleet.W104.PackedWitness OMA.S_oeis_a401119
theorem original_field_lower_bound : 8 ≤ diffUnif 96 39614081247908656022428811264 := by
  have h := canonical_lower_bound 96 32225184719722137277379226633 96 39614081247908656022428811264 30751086985107789042173836902 inputs inverse (by decide) (by decide) model original_row
  have hc : inputs.toFinset.card = 8 := by decide +kernel
  exact hc ▸ h
#print axioms original_field_lower_bound
end MathFleet.W104.OddFibres.N96P2R0
