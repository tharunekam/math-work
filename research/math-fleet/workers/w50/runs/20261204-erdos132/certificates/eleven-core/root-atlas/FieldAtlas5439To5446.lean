import FieldAtlasCases
import FieldExcludedPage09
import FieldExcludedPage10

namespace Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem block_5439 (j : Id) (lo : 5439≤j.val) (hi : j.val≤5446) :
    Residual j ∨ GlobalRootExcluded 6 (word 6 j) := by
  by_cases hit : j.val=5439
  · right
    have fixed : j=(⟨5439,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5439,by decide⟩ : Id)=15066896905288 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5439
  by_cases hit : j.val=5440
  · right
    have fixed : j=(⟨5440,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5440,by decide⟩ : Id)=10061397426312 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5440
  by_cases hit : j.val=5441
  · right
    have fixed : j=(⟨5441,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5441,by decide⟩ : Id)=15078573543560 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5441
  by_cases hit : j.val=5442
  · right
    have fixed : j=(⟨5442,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5442,by decide⟩ : Id)=15078841979016 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5442
  by_cases hit : j.val=5443
  · right
    have fixed : j=(⟨5443,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5443,by decide⟩ : Id)=10603251699848 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5443
  by_cases hit : j.val=5444
  · right
    have fixed : j=(⟨5444,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5444,by decide⟩ : Id)=14854182506632 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5444
  by_cases hit : j.val=5445
  · exact Or.inl (by simp [Residual,hit])
  by_cases hit : j.val=5446
  · right
    have fixed : j=(⟨5446,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5446,by decide⟩ : Id)=14940366745736 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5446
  omega

end Erdos132.FieldTables.CatalogueWord
#print axioms Erdos132.FieldTables.CatalogueWord.block_5439
