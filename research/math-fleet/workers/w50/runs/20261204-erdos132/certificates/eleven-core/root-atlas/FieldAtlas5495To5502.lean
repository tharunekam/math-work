import FieldAtlasCases
import FieldExcludedPage16
import FieldExcludedPage17

namespace Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem block_5495 (j : Id) (lo : 5495≤j.val) (hi : j.val≤5502) :
    Residual j ∨ GlobalRootExcluded 7 (word 7 j) := by
  by_cases hit : j.val=5495
  · right
    have fixed : j=(⟨5495,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5495,by decide⟩ : Id)=3950621354552275080 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5495
  by_cases hit : j.val=5496
  · right
    have fixed : j=(⟨5496,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5496,by decide⟩ : Id)=61482099339276424 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5496
  by_cases hit : j.val=5497
  · right
    have fixed : j=(⟨5497,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5497,by decide⟩ : Id)=1336202078684971656 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5497
  by_cases hit : j.val=5498
  · right
    have fixed : j=(⟨5498,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5498,by decide⟩ : Id)=3951993361638110344 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5498
  by_cases hit : j.val=5499
  · right
    have fixed : j=(⟨5499,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5499,by decide⟩ : Id)=3915998829851718792 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5499
  by_cases hit : j.val=5500
  · right
    have fixed : j=(⟨5500,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5500,by decide⟩ : Id)=2653192072917955720 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5500
  by_cases hit : j.val=5501
  · right
    have fixed : j=(⟨5501,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5501,by decide⟩ : Id)=3172300747289736 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5501
  by_cases hit : j.val=5502
  · right
    have fixed : j=(⟨5502,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5502,by decide⟩ : Id)=2630495490816902792 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5502
  omega

end Erdos132.FieldTables.CatalogueWord
#print axioms Erdos132.FieldTables.CatalogueWord.block_5495
