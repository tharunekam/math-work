import PhysicalTwentySix
import Canonical26
import Canonical24

namespace Green17Dyadic
open Green17Projected.Registry

theorem h4_iff_26_to_84_of_local_classification
    (classification : Green17Embed12.Catalogue.Covers profiles) :
    OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4WithLowerTo84 26 :=
  h4_iff_26_to_84_from_catalogue profiles classification both_original_exclusions even_refuted24

#print axioms h4_iff_26_to_84_of_local_classification
end Green17Dyadic
