import ElevenRoot5521Spokes
import ElevenRoot5522Chart
import ElevenRoot5523Star
import ElevenRoot5524Spokes

namespace Erdos132.ElevenNineRoots
open Erdos132.FieldTables Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)

/-- The four catalogue entries of arity nine, with no residual or field
classification hypothesis on the physical eleven-site configuration. -/
theorem all_nine (j : Id) (listed : Listed 9 j) : GlobalRootExcluded 9 (word 9 j) := by
  obtain ⟨lo,hi⟩ : 5521≤j.val ∧ j.val≤5524 := by
    rcases listed with ⟨bad,_⟩|⟨bad,_⟩|⟨bad,_⟩|⟨_,h⟩
    · omega
    · omega
    · omega
    · exact h
  have options : j.val=5521 ∨ j.val=5522 ∨ j.val=5523 ∨ j.val=5524 := by omega
  rcases options with a|b|c|d
  · have eq : j=(5521:Id) := Fin.ext a
    exact eq.symm ▸ Erdos132.ElevenRoot5521.excluded_5521
  · have eq : j=(5522:Id) := Fin.ext b
    exact eq.symm ▸ Erdos132.ElevenRoot5522.excluded_5522
  · have eq : j=(5523:Id) := Fin.ext c
    exact eq.symm ▸ Erdos132.ElevenRootExtension.excluded_5523
  · have eq : j=(5524:Id) := Fin.ext d
    exact eq.symm ▸ Erdos132.ElevenNineCircumradius.excluded_5524

end Erdos132.ElevenNineRoots
#print axioms Erdos132.ElevenNineRoots.all_nine
