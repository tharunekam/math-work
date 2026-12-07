import TwelveElevenFiveTypes
import ElevenAxialPhysical

namespace Erdos132.ElevenAxialCharts
open Erdos132.PlanarGram (Plane)
open Erdos132.TwelveTriangular (lengths)
open OMA.S_erdos_132 (rareDistances)

/-- The full twelve-site statement follows from coverage by the explicit
31 five-distance words on eleven sites. -/
theorem twelve_of_word_coverage
    (cover : ∀ B : Finset Plane, B.card=11 → (lengths B).card=5 →
      Erdos132.ElevenCappedCatalogue.Covered B)
    (A : Finset Plane) (size : A.card=12) : 2≤(rareDistances A).card :=
  Erdos132.TwelveTriangular.twelve_of_eleven_five_types
    (fun B n five => types_of_covered B (cover B n five)) A size

end Erdos132.ElevenAxialCharts
#print axioms Erdos132.ElevenAxialCharts.twelve_of_word_coverage
