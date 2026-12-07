import FieldExceptionalSixEmpty
import ExceptionalRecognition5428
import ExceptionalBlocks5428
import DenseSixRetained

namespace Erdos132.FieldTables.Exceptional
open Leaves Signature Signature.Data
open Erdos132.FieldTables.CatalogueWord (GlobalRootExcluded Listed word)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem reject5428 (m : Fin 6) (t : Nat) (h : t∈accepted5428 m.val) :
    ∃ st,Blocked 6 (one 6 word5428 st) ∧
      ∀ i : Fin 6,Leaves.digit 3 st i.val=spoke m.val t i.val := by
  fin_cases m
  · change t∈[660] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨74308,Leaves.Data.blocked155,by decide +kernel⟩
  · change t∈[1000] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨111776,Leaves.Data.blocked150,by decide +kernel⟩
  · change t∈[153] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨8977,Leaves.Data.blocked152,by decide +kernel⟩
  · change t∈[537] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨67665,Leaves.Data.blocked151,by decide +kernel⟩
  · change t∈[814] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨114842,Leaves.Data.blocked154,by decide +kernel⟩
  · change t∈[910] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨144410,Leaves.Data.blocked153,by decide +kernel⟩

theorem maximum_excluded_5428 : GlobalRootExcluded 6 (word 6 ⟨5428,by decide⟩) := by
  have same : word 6 ⟨5428,by decide⟩=word5428 := by decide +kernel
  rw [same]
  apply six_empty (accepted:=accepted5428) ?_ (by decide +kernel) recognize_5428 reject5428
  intro d physical
  obtain ⟨j,lo,hi,e⟩ := Erdos132.DenseSixRetained.physical d physical
  exact ⟨j,Or.inl ⟨rfl,lo,hi⟩,e⟩

end Erdos132.FieldTables.Exceptional
#print axioms Erdos132.FieldTables.Exceptional.maximum_excluded_5428
