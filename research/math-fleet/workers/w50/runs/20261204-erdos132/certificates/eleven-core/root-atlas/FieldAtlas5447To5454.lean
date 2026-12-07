import FieldAtlasCases
import FieldExcludedPage10
import FieldExcludedPage11

namespace Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem block_5447 (j : Id) (lo : 5447≤j.val) (hi : j.val≤5454) :
    Residual j ∨ GlobalRootExcluded 6 (word 6 j) := by
  by_cases hit : j.val=5447
  · right
    have fixed : j=(⟨5447,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5447,by decide⟩ : Id)=9029554352264 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5447
  by_cases hit : j.val=5448
  · right
    have fixed : j=(⟨5448,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5448,by decide⟩ : Id)=10052808061064 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5448
  by_cases hit : j.val=5449
  · right
    have fixed : j=(⟨5449,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5449,by decide⟩ : Id)=15078561448584 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5449
  by_cases hit : j.val=5450
  · exact Or.inl (by simp [Residual,hit])
  by_cases hit : j.val=5451
  · right
    have fixed : j=(⟨5451,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5451,by decide⟩ : Id)=231949542024 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5451
  by_cases hit : j.val=5452
  · right
    have fixed : j=(⟨5452,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5452,by decide⟩ : Id)=14864265556616 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5452
  by_cases hit : j.val=5453
  · exact Or.inl (by simp [Residual,hit])
  by_cases hit : j.val=5454
  · right
    have fixed : j=(⟨5454,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5454,by decide⟩ : Id)=5731804058760 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5454
  omega

end Erdos132.FieldTables.CatalogueWord
#print axioms Erdos132.FieldTables.CatalogueWord.block_5447
