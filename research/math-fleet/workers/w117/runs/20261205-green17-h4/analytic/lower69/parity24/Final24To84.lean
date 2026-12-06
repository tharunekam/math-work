import Canonical24
import Floor84

/-! Combine the 24-red lower bound with the genuine upper-84 reduction. -/
namespace Green17Dyadic

theorem h4_iff_range_24_to_84 :
    OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4WithLowerTo84 24 :=
  h4_iff_floor_to_84 24 (by decide) original_twenty_four

#print axioms h4_iff_range_24_to_84
end Green17Dyadic
