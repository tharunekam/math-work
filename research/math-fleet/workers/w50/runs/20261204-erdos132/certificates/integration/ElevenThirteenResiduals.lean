import ElevenClassifiedWords
import FieldRootAtlas

namespace Erdos132.ElevenMaximalRoot
open Erdos132.PlanarGram (Plane)
open Erdos132.FieldTables.CatalogueWord
open OMA.S_erdos_132 (rareDistances)

/-- Only the explicitly listed thirteen residual words remain after applying
the original numerical and geometric field certificates for every other root. -/
theorem two_rare_of_thirteen_residual_words
    (residual : ∀ n j, Listed n j → Residual j → GlobalRootExcluded n (word n j))
    (A : Finset Plane) (size : A.card=11) : 2≤(rareDistances A).card := by
  apply two_rare_of_listed_words _ A size
  intro n j listed
  rcases residual_or_excluded listed with outside|settled
  · exact residual n j listed outside
  · exact settled

end Erdos132.ElevenMaximalRoot
#print axioms Erdos132.ElevenMaximalRoot.two_rare_of_thirteen_residual_words
