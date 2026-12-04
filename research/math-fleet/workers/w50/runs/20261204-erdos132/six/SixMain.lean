import Geometry
import SixFrequency
import CycleOnSet
import FiveCycle

namespace Erdos132.SixSites

open OMA.S_erdos_132 (rareDistances)

/-- The unrestricted six-point case of the first Erdős 132 question. -/
theorem two_rare_of_card_six (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hn : A.card = 6) : 2 ≤ (rareDistances A).card := by
  by_contra! h
  obtain ⟨p,q,a,b,hp,hq,hpq,ha,hb,hab,all⟩ := SixFrequency.almost_two A hn h
  apply SixGeometry.no_six_almost_two ?_ hn hp hq hpq ha hb hab all
  intro S c d hs hc hd _ htwo x hx
  exact CycleOnSet.classifier_to_finset FiveColors.no_five_pattern
    FiveColors.cycle_of_five_light S c d hs hc hd htwo x hx

end Erdos132.SixSites

#print axioms Erdos132.SixSites.two_rare_of_card_six
