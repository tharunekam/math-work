import FieldAtlasCases
import FieldExcludedPage00

namespace Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem block_5359 (j : Id) (lo : 5359≤j.val) (hi : j.val≤5366) :
    Residual j ∨ GlobalRootExcluded 6 (word 6 j) := by
  by_cases hit : j.val=5359
  · exact Or.inl (by simp [Residual,hit])
  by_cases hit : j.val=5360
  · right
    have fixed : j=(⟨5360,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5360,by decide⟩ : Id)=14373108350976 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5360
  by_cases hit : j.val=5361
  · right
    have fixed : j=(⟨5361,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5361,by decide⟩ : Id)=14861665046528 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5361
  by_cases hit : j.val=5362
  · right
    have fixed : j=(⟨5362,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5362,by decide⟩ : Id)=14861967101952 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5362
  by_cases hit : j.val=5363
  · right
    have fixed : j=(⟨5363,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5363,by decide⟩ : Id)=13348909351424 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5363
  by_cases hit : j.val=5364
  · exact Or.inl (by simp [Residual,hit])
  by_cases hit : j.val=5365
  · right
    have fixed : j=(⟨5365,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5365,by decide⟩ : Id)=15076700983808 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5365
  by_cases hit : j.val=5366
  · right
    have fixed : j=(⟨5366,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5366,by decide⟩ : Id)=15067840025088 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5366
  omega

end Erdos132.FieldTables.CatalogueWord
#print axioms Erdos132.FieldTables.CatalogueWord.block_5359
