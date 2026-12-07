import FieldAtlasCases
import FieldExcludedPage05
import FieldExcludedPage06

namespace Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem block_5407 (j : Id) (lo : 5407≤j.val) (hi : j.val≤5414) :
    Residual j ∨ GlobalRootExcluded 6 (word 6 j) := by
  by_cases hit : j.val=5407
  · right
    have fixed : j=(⟨5407,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5407,by decide⟩ : Id)=14982054183432 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5407
  by_cases hit : j.val=5408
  · right
    have fixed : j=(⟨5408,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5408,by decide⟩ : Id)=15001400713736 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5408
  by_cases hit : j.val=5409
  · right
    have fixed : j=(⟨5409,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5409,by decide⟩ : Id)=4630279099400 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5409
  by_cases hit : j.val=5410
  · right
    have fixed : j=(⟨5410,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5410,by decide⟩ : Id)=9579926725640 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5410
  by_cases hit : j.val=5411
  · right
    have fixed : j=(⟨5411,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5411,by decide⟩ : Id)=10663615865864 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5411
  by_cases hit : j.val=5412
  · right
    have fixed : j=(⟨5412,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5412,by decide⟩ : Id)=10129985254408 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5412
  by_cases hit : j.val=5413
  · right
    have fixed : j=(⟨5413,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5413,by decide⟩ : Id)=14847081755656 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5413
  by_cases hit : j.val=5414
  · right
    have fixed : j=(⟨5414,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5414,by decide⟩ : Id)=1324229964808 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5414
  omega

end Erdos132.FieldTables.CatalogueWord
#print axioms Erdos132.FieldTables.CatalogueWord.block_5407
