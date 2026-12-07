import RamseyPaleyPerfectHashExistence
import RamseyPaleyShortHashes

namespace Erdos77PaleyRimLists

open Erdos77PaleyPerfectHash Erdos77PaleyShortHashes

/-- Every pair length has a five-perfect hash with an injective encoder,
including short and empty lengths. -/
theorem at_every_length (n : ℕ) : ∃ H : Fin (hashRows n) → Fin n → Fin 5,
    FivePerfect H ∧ Function.Injective (encode H) :=
  all_of_first_moment perfect_exists n

end Erdos77PaleyRimLists

#print axioms Erdos77PaleyRimLists.at_every_length
