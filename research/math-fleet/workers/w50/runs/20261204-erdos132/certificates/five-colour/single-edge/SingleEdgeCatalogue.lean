module
public import CoverageCatalogue
public import SingleEdgeProfiles
public section

namespace Erdos132.SingleEdgeProfiles
open Erdos132.Coverage.Catalogue

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The kernel identifies all eighteen numeric words against the checked catalogue. -/
theorem eight_words : ∀ i : Fin 14, word8 i = codes (⟨5507+i.val, by omega⟩ : Id) := by
  decide +kernel

theorem nine_words : ∀ i : Fin 4, word9 i = codes (⟨5521+i.val, by omega⟩ : Id) := by
  decide +kernel

end Erdos132.SingleEdgeProfiles
#print axioms Erdos132.SingleEdgeProfiles.eight_words
#print axioms Erdos132.SingleEdgeProfiles.nine_words
