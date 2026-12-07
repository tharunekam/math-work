import ExceptionalSinglePool5359
import DenseSixRetained

namespace Erdos132.FieldTables.Exceptional
open Erdos132.FieldTables.CatalogueWord (GlobalRootExcluded core_card word)
open Signature Signature.Data

theorem maximum_excluded_5359 : GlobalRootExcluded 6 (word 6 ⟨5359,by decide⟩) := by
  have eq : word 6 ⟨5359,by decide⟩=word5359 := by decide +kernel
  rw [eq]
  intro A x R ctx largest base
  have cap (C : Finset _) (sub : C⊆A) (safe : avoids C (R 4)) : C.card≤6 :=
    (core_card ctx) ▸ largest.2.2 C sub safe
  have valid : ∀ i j : Fin 6,i≠j → old word5359 i j<4 := by decide +kernel
  obtain ⟨a,b,c,p,q,r,ab,bc,_⟩ := select_three ctx cap (by
    intro d physical
    obtain ⟨i,lo,hi,e⟩ := Erdos132.DenseSixRetained.physical d physical
    exact ⟨i,Or.inl ⟨rfl,lo,hi⟩,e⟩)
    valid (fun _ _ ne => old_distance ctx valid base ne) accepted5359 pool5359
    recognize_5359 singles5359
  have ai : a.val<b.val := ab
  have bi : b.val<c.val := bc
  have ci : c.val<2 := c.isLt
  omega

end Erdos132.FieldTables.Exceptional
#print axioms Erdos132.FieldTables.Exceptional.maximum_excluded_5359
