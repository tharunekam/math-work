import FieldAtlasCases
import FieldExcludedPage19

namespace Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem block_5521 (j : Id) (lo : 5521≤j.val) (hi : j.val≤5524) :
    Residual j ∨ GlobalRootExcluded 9 (word 9 j) := by
  by_cases hit : j.val=5521
  · right
    have fixed : j=(⟨5521,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 9 (⟨5521,by decide⟩ : Id)=92718329741234759633180052751424 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5521
  by_cases hit : j.val=5522
  · right
    have fixed : j=(⟨5522,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 9 (⟨5522,by decide⟩ : Id)=10883976806207107429168765547584 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5522
  by_cases hit : j.val=5523
  · right
    have fixed : j=(⟨5523,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 9 (⟨5523,by decide⟩ : Id)=57236472349489369956295322968072 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5523
  by_cases hit : j.val=5524
  · right
    have fixed : j=(⟨5524,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 9 (⟨5524,by decide⟩ : Id)=139075638801387657701195619578504 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5524
  omega

end Erdos132.FieldTables.CatalogueWord
#print axioms Erdos132.FieldTables.CatalogueWord.block_5521
