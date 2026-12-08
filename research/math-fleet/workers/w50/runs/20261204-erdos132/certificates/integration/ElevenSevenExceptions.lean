import Eleven5471Direct
import Eleven5483Direct
import FieldAtlasCases

namespace Erdos132.ElevenSevenExceptions
open Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)

/-- Every residual seven-site catalogue entry is impossible in the
canonical Euclidean configuration of the eleven-site reduction. -/
theorem both (j : Id) (listed : Listed 7 j) (residual : Residual j) :
    GlobalRootExcluded 7 (word 7 j) := by
  have lo : 5471≤j.val := by rcases listed with h|h|h|h <;> omega
  have id : j.val=5471 ∨ j.val=5483 := by
    simp only [Residual,List.mem_cons,List.not_mem_nil,or_false] at residual
    omega
  rcases id with h|h
  · have eq : j=(5471:Id) := Fin.ext h
    rw [eq]
    exact ElevenRoot5471Direct.global_5471
  · have eq : j=(5483:Id) := Fin.ext h
    rw [eq]
    exact ElevenRoot5483Direct.excluded_5483

end Erdos132.ElevenSevenExceptions
#print axioms Erdos132.ElevenSevenExceptions.both
