import FieldAtlasCases
import FieldExcludedPage00
import FieldExcludedPage01

namespace Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem block_5367 (j : Id) (lo : 5367≤j.val) (hi : j.val≤5374) :
    Residual j ∨ GlobalRootExcluded 6 (word 6 j) := by
  by_cases hit : j.val=5367
  · right
    have fixed : j=(⟨5367,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5367,by decide⟩ : Id)=5731768373760 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5367
  by_cases hit : j.val=5368
  · right
    have fixed : j=(⟨5368,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5368,by decide⟩ : Id)=10526159835648 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5368
  by_cases hit : j.val=5369
  · right
    have fixed : j=(⟨5369,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5369,by decide⟩ : Id)=6255787938304 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5369
  by_cases hit : j.val=5370
  · exact Or.inl (by simp [Residual,hit])
  by_cases hit : j.val=5371
  · right
    have fixed : j=(⟨5371,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5371,by decide⟩ : Id)=6194450137152 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5371
  by_cases hit : j.val=5372
  · right
    have fixed : j=(⟨5372,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5372,by decide⟩ : Id)=1866198941760 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5372
  by_cases hit : j.val=5373
  · exact Or.inl (by simp [Residual,hit])
  by_cases hit : j.val=5374
  · right
    have fixed : j=(⟨5374,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5374,by decide⟩ : Id)=5706971381824 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5374
  omega

end Erdos132.FieldTables.CatalogueWord
#print axioms Erdos132.FieldTables.CatalogueWord.block_5367
