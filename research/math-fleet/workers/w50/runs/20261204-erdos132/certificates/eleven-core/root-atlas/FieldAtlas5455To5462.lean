import FieldAtlasCases
import FieldExcludedPage11
import FieldExcludedPage12

namespace Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem block_5455 (j : Id) (lo : 5455≤j.val) (hi : j.val≤5462) :
    Residual j ∨ GlobalRootExcluded 6 (word 6 j) := by
  by_cases hit : j.val=5455
  · right
    have fixed : j=(⟨5455,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5455,by decide⟩ : Id)=9013297751176 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5455
  by_cases hit : j.val=5456
  · right
    have fixed : j=(⟨5456,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5456,by decide⟩ : Id)=405648520 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5456
  by_cases hit : j.val=5457
  · right
    have fixed : j=(⟨5457,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5457,by decide⟩ : Id)=10603251173000 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5457
  by_cases hit : j.val=5458
  · right
    have fixed : j=(⟨5458,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5458,by decide⟩ : Id)=5732087170696 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5458
  by_cases hit : j.val=5459
  · right
    have fixed : j=(⟨5459,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5459,by decide⟩ : Id)=1675043866248 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5459
  by_cases hit : j.val=5460
  · right
    have fixed : j=(⟨5460,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5460,by decide⟩ : Id)=5025517373064 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5460
  by_cases hit : j.val=5461
  · right
    have fixed : j=(⟨5461,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5461,by decide⟩ : Id)=10121498166920 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5461
  by_cases hit : j.val=5462
  · right
    have fixed : j=(⟨5462,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5462,by decide⟩ : Id)=10043816744584 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5462
  omega

end Erdos132.FieldTables.CatalogueWord
#print axioms Erdos132.FieldTables.CatalogueWord.block_5455
