import Degree26Upper
import Degree26Normalization
import Degree26Lower

namespace MathFleet.W104.Degree26
open OMA.S_oeis_a401119

theorem dimension_twenty_six_exact : a 26=25 := by
  apply le_antisymm
  · apply Degree26Upper.upper_of_normalization
    intro d hd hu hf
    exact Degree26Normalization.normalize_slot (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2 hu hf
  · exact canonical_lower

#print axioms dimension_twenty_six_exact
end MathFleet.W104.Degree26
