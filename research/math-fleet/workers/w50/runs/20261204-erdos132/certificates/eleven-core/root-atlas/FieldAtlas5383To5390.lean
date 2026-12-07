import FieldAtlasCases
import FieldExcludedPage02
import FieldExcludedPage03

namespace Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem block_5383 (j : Id) (lo : 5383≤j.val) (hi : j.val≤5390) :
    Residual j ∨ GlobalRootExcluded 6 (word 6 j) := by
  by_cases hit : j.val=5383
  · right
    have fixed : j=(⟨5383,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5383,by decide⟩ : Id)=9975515062848 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5383
  by_cases hit : j.val=5384
  · right
    have fixed : j=(⟨5384,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5384,by decide⟩ : Id)=14871784071744 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5384
  by_cases hit : j.val=5385
  · right
    have fixed : j=(⟨5385,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5385,by decide⟩ : Id)=14941403488832 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5385
  by_cases hit : j.val=5386
  · right
    have fixed : j=(⟨5386,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5386,by decide⟩ : Id)=15010160714304 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5386
  by_cases hit : j.val=5387
  · right
    have fixed : j=(⟨5387,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5387,by decide⟩ : Id)=15078880191040 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5387
  by_cases hit : j.val=5388
  · right
    have fixed : j=(⟨5388,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5388,by decide⟩ : Id)=15007727264320 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5388
  by_cases hit : j.val=5389
  · right
    have fixed : j=(⟨5389,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5389,by decide⟩ : Id)=10053479080512 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5389
  by_cases hit : j.val=5390
  · right
    have fixed : j=(⟨5390,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5390,by decide⟩ : Id)=10112517907008 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5390
  omega

end Erdos132.FieldTables.CatalogueWord
#print axioms Erdos132.FieldTables.CatalogueWord.block_5383
