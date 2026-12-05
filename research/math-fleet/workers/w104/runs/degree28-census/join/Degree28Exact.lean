import Degree28Upper
import Degree28Normalization
import Degree28NamedLower

namespace MathFleet.W104.Degree28
open OMA.S_oeis_a401119

theorem dimension_twenty_eight_exact : a 28=3 := by
  apply le_antisymm
  · apply Degree28Upper.upper_of_normalization
    intro d hd hu hf
    exact Degree28Normalization.normalize_slot (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2 hu hf
  · exact canonical_lower

#print axioms dimension_twenty_eight_exact
end MathFleet.W104.Degree28
