import CircumcenterTranscendence
import OneRareConcentration

namespace Erdos132.OneRareTranscendence

open Erdos132.CircleIncidence (Plane)
open Erdos132.CircumcenterTranscendence (dimension)
open OMA.S_erdos_132 (rareDistances)

/-- A configuration with at most one rare distance has coordinate field of
transcendence degree at most (7N+3)/4. -/
theorem bound (A : Finset Plane) (few : (rareDistances A).card ≤ 1) :
    4*dimension A ≤ 7*A.card + 3 := by
  have concentration := OneRareConcentration.one_rare A few
  have loss := CircumcenterTranscendence.dimension_loss A
  omega

theorem two_rare (A : Finset Plane) (high : 7*A.card + 3 < 4*dimension A) :
    2 ≤ (rareDistances A).card := by
  by_contra! few
  have cap := bound A (by omega)
  omega

end Erdos132.OneRareTranscendence
#print axioms Erdos132.OneRareTranscendence.bound
#print axioms Erdos132.OneRareTranscendence.two_rare
