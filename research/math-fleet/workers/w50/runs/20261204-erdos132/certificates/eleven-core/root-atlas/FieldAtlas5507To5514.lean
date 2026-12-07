import FieldAtlasCases
import FieldExcludedPage17
import FieldExcludedPage18

namespace Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem block_5507 (j : Id) (lo : 5507≤j.val) (hi : j.val≤5514) :
    Residual j ∨ GlobalRootExcluded 8 (word 8 j) := by
  by_cases hit : j.val=5507
  · right
    have fixed : j=(⟨5507,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 8 (⟨5507,by decide⟩ : Id)=8170302938661598682939392 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5507
  by_cases hit : j.val=5508
  · right
    have fixed : j=(⟨5508,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 8 (⟨5508,by decide⟩ : Id)=5526443110882443023654976 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5508
  by_cases hit : j.val=5509
  · right
    have fixed : j=(⟨5509,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 8 (⟨5509,by decide⟩ : Id)=77329224146715377738304 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5509
  by_cases hit : j.val=5510
  · right
    have fixed : j=(⟨5510,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 8 (⟨5510,by decide⟩ : Id)=425607174987883607491648 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5510
  by_cases hit : j.val=5511
  · right
    have fixed : j=(⟨5511,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 8 (⟨5511,by decide⟩ : Id)=4878217446198247080661576 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5511
  by_cases hit : j.val=5512
  · right
    have fixed : j=(⟨5512,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 8 (⟨5512,by decide⟩ : Id)=5829330541533763530723912 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5512
  by_cases hit : j.val=5513
  · right
    have fixed : j=(⟨5513,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 8 (⟨5513,by decide⟩ : Id)=3066247979508580284736584 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5513
  by_cases hit : j.val=5514
  · right
    have fixed : j=(⟨5514,by decide⟩ : Id) := Fin.ext hit
    subst j
    have binary_to_octal : word 8 (⟨5514,by decide⟩ : Id)=388065364965513298289736 := by decide +kernel
    rw [binary_to_octal]
    exact global_of_excluded Erdos132.FieldTables.excluded_5514
  omega

end Erdos132.FieldTables.CatalogueWord
#print axioms Erdos132.FieldTables.CatalogueWord.block_5507
