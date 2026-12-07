import FieldAtlasCases
import FieldExcludedPage15
import FieldExcludedPage16

namespace Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem block_5487 (j : Id) (lo : 5487≤j.val) (hi : j.val≤5494) :
    Residual j ∨ GlobalRootExcluded 7 (word 7 j) := by
  by_cases hit : j.val=5487
  · right
    have fixed : j=(⟨5487,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5487,by decide⟩ : Id)=1466244043117245448 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5487
  by_cases hit : j.val=5488
  · right
    have fixed : j=(⟨5488,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5488,by decide⟩ : Id)=1299574454795960392 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5488
  by_cases hit : j.val=5489
  · right
    have fixed : j=(⟨5489,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5489,by decide⟩ : Id)=3946116595283988552 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5489
  by_cases hit : j.val=5490
  · right
    have fixed : j=(⟨5490,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5490,by decide⟩ : Id)=2635170057002779720 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5490
  by_cases hit : j.val=5491
  · right
    have fixed : j=(⟨5491,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5491,by decide⟩ : Id)=2347054425214387272 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5491
  by_cases hit : j.val=5492
  · right
    have fixed : j=(⟨5492,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5492,by decide⟩ : Id)=3952029078422824008 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5492
  by_cases hit : j.val=5493
  · right
    have fixed : j=(⟨5493,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5493,by decide⟩ : Id)=2653192076275524680 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5493
  by_cases hit : j.val=5494
  · right
    have fixed : j=(⟨5494,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 7 (⟨5494,by decide⟩ : Id)=3897914426447209544 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5494
  omega

end Erdos132.FieldTables.CatalogueWord
#print axioms Erdos132.FieldTables.CatalogueWord.block_5487
