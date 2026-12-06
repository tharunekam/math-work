import Degree26Upper
import Degree26Normalization
import FleetResearch.W23.A401119.FiveFamilyCount

namespace MathFleet.W104.Degree26
open OMA.S_oeis_a401119 MathFleet.W23.A401119

theorem dimension_twenty_six_exact : a 26=25 := by
  apply le_antisymm
  · apply Degree26Upper.upper_of_normalization
    intro d hd hu hf
    exact Degree26Normalization.normalize_slot (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2 hu hf
  · have lower := two_totient_add_one_le_a_of_mod_four (n:=26) (by decide) (by decide)
    rwa [show 2*Nat.totient (26/2)+1=25 by decide +kernel] at lower

#print axioms dimension_twenty_six_exact
end MathFleet.W104.Degree26
