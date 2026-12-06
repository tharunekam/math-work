import FrontNineTwentyFive
import AllPhysicalBuckets
import Canonical26
import Canonical24

namespace Green17Dyadic
open Green17Projected.Registry Green17Prefix204 Green17Tight139 Green17Embed12 Green17Embed12.Catalogue

theorem h4_iff_25_to_84_of_front_nine (classification : FrontNineComplete) :
    OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4WithLowerTo84 25 := by
  rw [h4_iff_range_21_to_84]
  constructor
  · intro h r hr hb low high last penult tail
    exact h r hr hb (by omega) high last penult tail
  · intro h r hr hb _ high last penult tail
    let f:=extend139 r
    have m : Original278 f:=original139 r hr hb
    have c : Coloring f:=⟨m.free,m.hit⟩
    have floors:=Green17ParityBound.both_of_even 12 (fun g z=>Nat.le_of_not_gt (even_refuted24 g z)) f m
    have e : 12≤Green17Embed12.Catalogue.population (half f 0) 139 := by
      simpa only [catalogue_population_count,half,Nat.add_zero] using floors.1.1
    have o : 12≤Green17Embed12.Catalogue.population (half f 1) 139 := by
      simpa only [catalogue_population_count,half] using floors.1.2
    have lower:=twenty_five_from_front all_physical_buckets classification f c penult last e o
    rw [catalogue_population_count] at lower
    exact h r hr hb (Nat.le_trans lower (count_le_original_card24 r)) high last penult tail

#print axioms h4_iff_25_to_84_of_front_nine
end Green17Dyadic
