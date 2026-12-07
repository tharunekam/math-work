import FieldAtlasCases
import FieldExcludedPage07
import FieldExcludedPage08

namespace Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem block_5423 (j : Id) (lo : 5423≤j.val) (hi : j.val≤5430) :
    Residual j ∨ GlobalRootExcluded 6 (word 6 j) := by
  by_cases hit : j.val=5423
  · right
    have fixed : j=(⟨5423,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5423,by decide⟩ : Id)=9028309165128 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5423
  by_cases hit : j.val=5424
  · right
    have fixed : j=(⟨5424,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5424,by decide⟩ : Id)=13349180482632 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5424
  by_cases hit : j.val=5425
  · right
    have fixed : j=(⟨5425,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5425,by decide⟩ : Id)=15001669149768 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5425
  by_cases hit : j.val=5426
  · right
    have fixed : j=(⟨5426,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5426,by decide⟩ : Id)=1652545889352 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5426
  by_cases hit : j.val=5427
  · right
    have fixed : j=(⟨5427,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5427,by decide⟩ : Id)=4630166185032 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5427
  by_cases hit : j.val=5428
  · exact Or.inl (by simp [Residual,hit])
  by_cases hit : j.val=5429
  · right
    have fixed : j=(⟨5429,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5429,by decide⟩ : Id)=1729853465672 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5429
  by_cases hit : j.val=5430
  · right
    have fixed : j=(⟨5430,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5430,by decide⟩ : Id)=13340477563976 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5430
  omega

end Erdos132.FieldTables.CatalogueWord
#print axioms Erdos132.FieldTables.CatalogueWord.block_5423
