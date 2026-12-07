import FieldAtlasCases
import FieldExcludedPage06
import FieldExcludedPage07

namespace Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem block_5415 (j : Id) (lo : 5415≤j.val) (hi : j.val≤5422) :
    Residual j ∨ GlobalRootExcluded 6 (word 6 j) := by
  by_cases hit : j.val=5415
  · right
    have fixed : j=(⟨5415,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5415,by decide⟩ : Id)=15060336644168 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5415
  by_cases hit : j.val=5416
  · right
    have fixed : j=(⟨5416,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5416,by decide⟩ : Id)=15052973350984 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5416
  by_cases hit : j.val=5417
  · right
    have fixed : j=(⟨5417,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5417,by decide⟩ : Id)=9916279194696 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5417
  by_cases hit : j.val=5418
  · right
    have fixed : j=(⟨5418,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5418,by decide⟩ : Id)=13976094704712 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5418
  by_cases hit : j.val=5419
  · right
    have fixed : j=(⟨5419,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5419,by decide⟩ : Id)=14872537269320 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5419
  by_cases hit : j.val=5420
  · exact Or.inl (by simp [Residual,hit])
  by_cases hit : j.val=5421
  · right
    have fixed : j=(⟨5421,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5421,by decide⟩ : Id)=231949542472 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5421
  by_cases hit : j.val=5422
  · right
    have fixed : j=(⟨5422,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5422,by decide⟩ : Id)=1807126963272 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5422
  omega

end Erdos132.FieldTables.CatalogueWord
#print axioms Erdos132.FieldTables.CatalogueWord.block_5415
