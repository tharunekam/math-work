import FieldAtlasCases
import FieldExcludedPage18
import FieldExcludedPage19

namespace Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem block_5515 (j : Id) (lo : 5515≤j.val) (hi : j.val≤5520) :
    Residual j ∨ GlobalRootExcluded 8 (word 8 j) := by
  by_cases hit : j.val=5515
  · right
    have fixed : j=(⟨5515,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 8 (⟨5515,by decide⟩ : Id)=5531165564979405776060552 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5515
  by_cases hit : j.val=5516
  · right
    have fixed : j=(⟨5516,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 8 (⟨5516,by decide⟩ : Id)=48635332558132710543496 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5516
  by_cases hit : j.val=5517
  · right
    have fixed : j=(⟨5517,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 8 (⟨5517,by decide⟩ : Id)=8289693605703446317084808 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5517
  by_cases hit : j.val=5518
  · right
    have fixed : j=(⟨5518,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 8 (⟨5518,by decide⟩ : Id)=8289551940180350483870856 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5518
  by_cases hit : j.val=5519
  · right
    have fixed : j=(⟨5519,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 8 (⟨5519,by decide⟩ : Id)=8289552210677802278696072 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5519
  by_cases hit : j.val=5520
  · right
    have fixed : j=(⟨5520,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 8 (⟨5520,by decide⟩ : Id)=2763184220201722230974088 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5520
  omega

end Erdos132.FieldTables.CatalogueWord
#print axioms Erdos132.FieldTables.CatalogueWord.block_5515
