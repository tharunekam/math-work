import FieldAtlasCases
import FieldExcludedPage13
import FieldExcludedPage14

namespace Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem block_5471 (j : Id) (lo : 5471≤j.val) (hi : j.val≤5478) :
    Residual j ∨ GlobalRootExcluded 7 (word 7 j) := by
  by_cases hit : j.val=5471
  · exact Or.inl (by simp [Residual,hit])
  by_cases hit : j.val=5472
  · right
    have fixed : j=(⟨5472,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5472,by decide⟩ : Id)=3641197151696195584 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5472
  by_cases hit : j.val=5473
  · right
    have fixed : j=(⟨5473,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5473,by decide⟩ : Id)=1606413496011493376 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5473
  by_cases hit : j.val=5474
  · right
    have fixed : j=(⟨5474,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5474,by decide⟩ : Id)=1621934134502883840 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5474
  by_cases hit : j.val=5475
  · right
    have fixed : j=(⟨5475,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5475,by decide⟩ : Id)=1317664296838210048 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5475
  by_cases hit : j.val=5476
  · right
    have fixed : j=(⟨5476,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5476,by decide⟩ : Id)=1317660938857718272 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5476
  by_cases hit : j.val=5477
  · right
    have fixed : j=(⟨5477,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5477,by decide⟩ : Id)=1501963695671480384 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5477
  by_cases hit : j.val=5478
  · right
    have fixed : j=(⟨5478,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5478,by decide⟩ : Id)=2739113979229053504 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5478
  omega

end Erdos132.FieldTables.CatalogueWord
#print axioms Erdos132.FieldTables.CatalogueWord.block_5471
