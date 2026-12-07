import FieldAtlasCases
import FieldExcludedPage04
import FieldExcludedPage05

namespace Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem block_5399 (j : Id) (lo : 5399≤j.val) (hi : j.val≤5406) :
    Residual j ∨ GlobalRootExcluded 6 (word 6 j) := by
  by_cases hit : j.val=5399
  · right
    have fixed : j=(⟨5399,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5399,by decide⟩ : Id)=5028654392384 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5399
  by_cases hit : j.val=5400
  · right
    have fixed : j=(⟨5400,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5400,by decide⟩ : Id)=10672243582016 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5400
  by_cases hit : j.val=5401
  · exact Or.inl (by simp [Residual,hit])
  by_cases hit : j.val=5402
  · right
    have fixed : j=(⟨5402,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5402,by decide⟩ : Id)=14520265258048 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5402
  by_cases hit : j.val=5403
  · right
    have fixed : j=(⟨5403,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5403,by decide⟩ : Id)=10051602134080 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5403
  by_cases hit : j.val=5404
  · right
    have fixed : j=(⟨5404,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5404,by decide⟩ : Id)=10051723015232 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5404
  by_cases hit : j.val=5405
  · right
    have fixed : j=(⟨5405,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5405,by decide⟩ : Id)=8951016043584 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5405
  by_cases hit : j.val=5406
  · right
    have fixed : j=(⟨5406,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 6 (⟨5406,by decide⟩ : Id)=14527861694472 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5406
  omega

end Erdos132.FieldTables.CatalogueWord
#print axioms Erdos132.FieldTables.CatalogueWord.block_5399
