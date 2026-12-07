import FieldAtlasCases
import FieldExcludedPage03
import FieldExcludedPage04

namespace Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem block_5391 (j : Id) (lo : 5391≤j.val) (hi : j.val≤5398) :
    Residual j ∨ GlobalRootExcluded 6 (word 6 j) := by
  by_cases hit : j.val=5391
  · right
    have fixed : j=(⟨5391,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5391,by decide⟩ : Id)=5104602817088 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5391
  by_cases hit : j.val=5392
  · right
    have fixed : j=(⟨5392,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5392,by decide⟩ : Id)=9915102503488 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5392
  by_cases hit : j.val=5393
  · right
    have fixed : j=(⟨5393,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5393,by decide⟩ : Id)=15001554100800 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5393
  by_cases hit : j.val=5394
  · right
    have fixed : j=(⟨5394,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5394,by decide⟩ : Id)=9916311929920 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5394
  by_cases hit : j.val=5395
  · right
    have fixed : j=(⟨5395,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5395,by decide⟩ : Id)=15078861308992 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5395
  by_cases hit : j.val=5396
  · right
    have fixed : j=(⟨5396,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5396,by decide⟩ : Id)=14310835258432 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5396
  by_cases hit : j.val=5397
  · right
    have fixed : j=(⟨5397,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5397,by decide⟩ : Id)=10603504636992 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5397
  by_cases hit : j.val=5398
  · right
    have fixed : j=(⟨5398,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5398,by decide⟩ : Id)=1744851473472 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5398
  omega

end Erdos132.FieldTables.CatalogueWord
#print axioms Erdos132.FieldTables.CatalogueWord.block_5391
