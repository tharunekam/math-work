import SharpTwoLayer
import RankOneW50

namespace Erdos132W50.Cutoff

/-- All planar sets of size at least the explicit threshold have two distinct
distances of multiplicity between one and their cardinality, inclusive. -/
theorem two_rare_explicit (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (size : cutoff 2 2 ≤ A.card) : 2 ≤ (OMA.S_erdos_132.rareDistances A).card :=
  two_rare_from_rank_one OMA.w50RankOne A size

end Erdos132W50.Cutoff

#print axioms Erdos132W50.Cutoff.two_rare_explicit
