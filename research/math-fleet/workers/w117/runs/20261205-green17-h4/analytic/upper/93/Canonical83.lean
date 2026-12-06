import Canonical93
import Upper93

/-! Specialize the registered H4 with the 93-cell upper bound. -/
namespace Green17Dyadic
theorem h4_iff_range_21_to_83 : OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4WithRange21To83 :=
  h4_iff_21_to_83_if_upper Green17Upper.Ends93.twenty_eight_in_93
#print axioms h4_iff_range_21_to_83
end Green17Dyadic
