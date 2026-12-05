import Degree22Upper
import Degree22Normalization
import FleetResearch.W23.A401119.FiveFamilyCount

namespace MathFleet.W104.Degree22
open OMA.S_oeis_a401119 MathFleet.W23.A401119

theorem dimension_twenty_two_exact : a 22=21 := by
  apply le_antisymm
  · apply Degree22Upper.upper_of_normalization
    intro d hd hu hf
    exact Degree22Normalization.normalize_slot (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2 hu hf
  · have lower := two_totient_add_one_le_a_of_mod_four (n:=22) (by decide) (by decide)
    rwa [show 2*Nat.totient (22/2)+1=21 by decide +kernel] at lower

#print axioms dimension_twenty_two_exact
end MathFleet.W104.Degree22
