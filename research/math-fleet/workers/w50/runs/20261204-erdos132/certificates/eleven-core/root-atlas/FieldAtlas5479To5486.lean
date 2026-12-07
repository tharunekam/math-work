import FieldAtlasCases
import FieldExcludedPage14
import FieldExcludedPage15

namespace Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem block_5479 (j : Id) (lo : 5479≤j.val) (hi : j.val≤5486) :
    Residual j ∨ GlobalRootExcluded 7 (word 7 j) := by
  by_cases hit : j.val=5479
  · right
    have fixed : j=(⟨5479,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5479,by decide⟩ : Id)=1193565522252603968 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5479
  by_cases hit : j.val=5480
  · right
    have fixed : j=(⟨5480,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5480,by decide⟩ : Id)=2635213487846302272 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5480
  by_cases hit : j.val=5481
  · right
    have fixed : j=(⟨5481,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5481,by decide⟩ : Id)=3513735794926395968 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5481
  by_cases hit : j.val=5482
  · right
    have fixed : j=(⟨5482,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5482,by decide⟩ : Id)=2506257599671305280 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5482
  by_cases hit : j.val=5483
  · exact Or.inl (by simp [Residual,hit])
  by_cases hit : j.val=5484
  · right
    have fixed : j=(⟨5484,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5484,by decide⟩ : Id)=2757131175996204096 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5484
  by_cases hit : j.val=5485
  · right
    have fixed : j=(⟨5485,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5485,by decide⟩ : Id)=1318152479986263104 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5485
  by_cases hit : j.val=5486
  · right
    have fixed : j=(⟨5486,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5486,by decide⟩ : Id)=1213800599229871168 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5486
  omega

end Erdos132.FieldTables.CatalogueWord
#print axioms Erdos132.FieldTables.CatalogueWord.block_5479
