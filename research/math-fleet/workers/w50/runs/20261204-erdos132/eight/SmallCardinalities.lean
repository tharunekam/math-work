import FiveMain
import SixMain
import SevenMain
import EightMain

namespace Erdos132.SmallCardinalities

/-- The finite assertion of Erdős 132 holds from its starting cardinality
through eight, for arbitrary configurations in the Euclidean plane. -/
theorem five_through_eight (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (at_least : 5 ≤ A.card) (at_most : A.card ≤ 8) :
    2 ≤ (OMA.S_erdos_132.rareDistances A).card := by
  have sizes : A.card=5 ∨ A.card=6 ∨ A.card=7 ∨ A.card=8 := by omega
  rcases sizes with h|h|h|h
  · exact Erdos132.FiveSites.two_rare_of_card_five A h
  · exact Erdos132.SixSites.two_rare_of_card_six A h
  · exact Erdos132.Seven.two_rare_of_card_seven A h
  · exact Erdos132.DiameterSeparation.two_rare_of_card_eight A h

end Erdos132.SmallCardinalities

#print axioms Erdos132.SmallCardinalities.five_through_eight
