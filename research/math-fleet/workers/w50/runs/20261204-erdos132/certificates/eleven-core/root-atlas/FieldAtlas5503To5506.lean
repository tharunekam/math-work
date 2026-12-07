import FieldAtlasCases
import FieldExcludedPage17

namespace Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem block_5503 (j : Id) (lo : 5503≤j.val) (hi : j.val≤5506) :
    Residual j ∨ GlobalRootExcluded 7 (word 7 j) := by
  by_cases hit : j.val=5503
  · right
    have fixed : j=(⟨5503,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5503,by decide⟩ : Id)=3952766842133288584 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5503
  by_cases hit : j.val=5504
  · right
    have fixed : j=(⟨5504,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5504,by decide⟩ : Id)=2632468898635323016 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5504
  by_cases hit : j.val=5505
  · right
    have fixed : j=(⟨5505,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5505,by decide⟩ : Id)=3898548961843619464 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5505
  by_cases hit : j.val=5506
  · right
    have fixed : j=(⟨5506,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5506,by decide⟩ : Id)=3934577758862583432 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5506
  omega

end Erdos132.FieldTables.CatalogueWord
#print axioms Erdos132.FieldTables.CatalogueWord.block_5503
