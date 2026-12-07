import FieldExceptionalSixEmpty
import ExceptionalRecognition5420
import ExceptionalBlocks5420
import DenseSixRetained

namespace Erdos132.FieldTables.Exceptional
open Leaves Signature Signature.Data
open Erdos132.FieldTables.CatalogueWord (GlobalRootExcluded Listed word)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem reject5420 (m : Fin 6) (t : Nat) (h : t∈accepted5420 m.val) :
    ∃ st,Blocked 6 (one 6 word5420 st) ∧
      ∀ i : Fin 6,Leaves.digit 3 st i.val=spoke m.val t i.val := by
  fin_cases m
  · change t∈[660] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨74308,Leaves.Data.blocked149,by decide +kernel⟩
  · change t∈[0,1023] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h
    · subst t
      exact ⟨32,Leaves.Data.blocked143,by decide +kernel⟩
    · subst t
      exact ⟨112355,Leaves.Data.blocked148,by decide +kernel⟩
  · change t∈[417] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨42241,Leaves.Data.blocked145,by decide +kernel⟩
  · change t∈[609] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨71809,Leaves.Data.blocked144,by decide +kernel⟩
  · change t∈[354] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨49794,Leaves.Data.blocked147,by decide +kernel⟩
  · change t∈[402] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨136258,Leaves.Data.blocked146,by decide +kernel⟩

theorem maximum_excluded_5420 : GlobalRootExcluded 6 (word 6 ⟨5420,by decide⟩) := by
  have same : word 6 ⟨5420,by decide⟩=word5420 := by decide +kernel
  rw [same]
  apply six_empty (accepted:=accepted5420) ?_ (by decide +kernel) recognize_5420 reject5420
  intro d physical
  obtain ⟨j,lo,hi,e⟩ := Erdos132.DenseSixRetained.physical d physical
  exact ⟨j,Or.inl ⟨rfl,lo,hi⟩,e⟩

end Erdos132.FieldTables.Exceptional
#print axioms Erdos132.FieldTables.Exceptional.maximum_excluded_5420
