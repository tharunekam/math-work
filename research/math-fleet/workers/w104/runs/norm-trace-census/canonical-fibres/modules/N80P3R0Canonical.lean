import N80P3R0Anchor
namespace MathFleet.W104.OddFibres.N80P3R0
open MathFleet.W23.A401119 MathFleet.W104.PackedWitness OMA.S_oeis_a401119
theorem original_field_lower_bound : 10 ≤ diffUnif 80 604462909666027343183744 := by
  have h := canonical_lower_bound 80 575576769250691235605983 80 604462909666027343183744 1109039764380316590178485 inputs inverse (by decide) (by decide) model original_row
  have hc : inputs.toFinset.card = 10 := by decide +kernel
  exact hc ▸ h
#print axioms original_field_lower_bound
end MathFleet.W104.OddFibres.N80P3R0
