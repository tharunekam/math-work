import Bridge
import FiveObstruction

namespace Erdos132.FiveSites

open OMA.S_erdos_132

/-- The first unrestricted cardinality in Erdős 132. -/
theorem two_rare_of_card_five (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hn : A.card = 5) : 2 ≤ (rareDistances A).card := by
  by_contra! h
  obtain ⟨p,a,b,mask,hp,_,ha,hb,light,lengths⟩ := FiveBridge.five_pattern A hn h
  exact FiveColors.no_five_pattern p hp a b ha hb mask light lengths

end Erdos132.FiveSites

#print axioms Erdos132.FiveSites.two_rare_of_card_five
