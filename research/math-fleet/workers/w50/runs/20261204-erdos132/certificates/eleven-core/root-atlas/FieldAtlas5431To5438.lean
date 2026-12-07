import FieldAtlasCases
import FieldExcludedPage08
import FieldExcludedPage09

namespace Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem block_5431 (j : Id) (lo : 5431≤j.val) (hi : j.val≤5438) :
    Residual j ∨ GlobalRootExcluded 6 (word 6 j) := by
  by_cases hit : j.val=5431
  · right
    have fixed : j=(⟨5431,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5431,by decide⟩ : Id)=782796432456 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5431
  by_cases hit : j.val=5432
  · right
    have fixed : j=(⟨5432,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5432,by decide⟩ : Id)=14528033956936 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5432
  by_cases hit : j.val=5433
  · right
    have fixed : j=(⟨5433,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5433,by decide⟩ : Id)=1333627499592 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5433
  by_cases hit : j.val=5434
  · right
    have fixed : j=(⟨5434,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5434,by decide⟩ : Id)=10052545328200 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5434
  by_cases hit : j.val=5435
  · right
    have fixed : j=(⟨5435,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5435,by decide⟩ : Id)=14855673787464 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5435
  by_cases hit : j.val=5436
  · right
    have fixed : j=(⟨5436,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5436,by decide⟩ : Id)=14855675917384 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5436
  by_cases hit : j.val=5437
  · right
    have fixed : j=(⟨5437,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5437,by decide⟩ : Id)=10051467949128 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5437
  by_cases hit : j.val=5438
  · right
    have fixed : j=(⟨5438,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5438,by decide⟩ : Id)=10053615432776 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5438
  omega

end Erdos132.FieldTables.CatalogueWord
#print axioms Erdos132.FieldTables.CatalogueWord.block_5431
