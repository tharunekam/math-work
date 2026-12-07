import FieldAtlasCases
import FieldExcludedPage12
import FieldExcludedPage13

namespace Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem block_5463 (j : Id) (lo : 5463≤j.val) (hi : j.val≤5469) :
    Residual j ∨ GlobalRootExcluded 6 (word 6 j) := by
  by_cases hit : j.val=5463
  · right
    have fixed : j=(⟨5463,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5463,by decide⟩ : Id)=5181127599752 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5463
  by_cases hit : j.val=5464
  · right
    have fixed : j=(⟨5464,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5464,by decide⟩ : Id)=9494065391240 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5464
  by_cases hit : j.val=5465
  · right
    have fixed : j=(⟨5465,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5465,by decide⟩ : Id)=10610756888200 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5465
  by_cases hit : j.val=5466
  · right
    have fixed : j=(⟨5466,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5466,by decide⟩ : Id)=10129066210952 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5466
  by_cases hit : j.val=5467
  · right
    have fixed : j=(⟨5467,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5467,by decide⟩ : Id)=6128304207496 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5467
  by_cases hit : j.val=5468
  · right
    have fixed : j=(⟨5468,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5468,by decide⟩ : Id)=10526350718600 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5468
  by_cases hit : j.val=5469
  · exact Or.inl (by simp [Residual,hit])
  omega

end Erdos132.FieldTables.CatalogueWord
#print axioms Erdos132.FieldTables.CatalogueWord.block_5463
