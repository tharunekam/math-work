import Final138
import Floor84

/-! Restrict the original Green17 residual to red counts between 22 and 84. -/
namespace Green17Dyadic

theorem h4_iff_range_22_to_84 :
    OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4WithLowerTo84 22 :=
  h4_iff_floor_to_84 22 (by decide) Green17Original138.twenty_two

#print axioms h4_iff_range_22_to_84
end Green17Dyadic
