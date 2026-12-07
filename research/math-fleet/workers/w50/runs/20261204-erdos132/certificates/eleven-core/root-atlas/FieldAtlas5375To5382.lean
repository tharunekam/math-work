import FieldAtlasCases
import FieldExcludedPage01
import FieldExcludedPage02

namespace Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem block_5375 (j : Id) (lo : 5375≤j.val) (hi : j.val≤5382) :
    Residual j ∨ GlobalRootExcluded 6 (word 6 j) := by
  by_cases hit : j.val=5375
  · right
    have fixed : j=(⟨5375,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5375,by decide⟩ : Id)=15051746508864 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5375
  by_cases hit : j.val=5376
  · right
    have fixed : j=(⟨5376,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5376,by decide⟩ : Id)=10517334786112 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5376
  by_cases hit : j.val=5377
  · right
    have fixed : j=(⟨5377,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5377,by decide⟩ : Id)=5019793424448 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5377
  by_cases hit : j.val=5378
  · right
    have fixed : j=(⟨5378,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5378,by decide⟩ : Id)=5043650601024 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5378
  by_cases hit : j.val=5379
  · right
    have fixed : j=(⟨5379,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5379,by decide⟩ : Id)=13977035776064 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5379
  by_cases hit : j.val=5380
  · right
    have fixed : j=(⟨5380,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5380,by decide⟩ : Id)=10112905879616 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5380
  by_cases hit : j.val=5381
  · right
    have fixed : j=(⟨5381,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5381,by decide⟩ : Id)=14990526710336 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5381
  by_cases hit : j.val=5382
  · right
    have fixed : j=(⟨5382,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5382,by decide⟩ : Id)=14853360386624 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5382
  omega

end Erdos132.FieldTables.CatalogueWord
#print axioms Erdos132.FieldTables.CatalogueWord.block_5375
