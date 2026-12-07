import FieldExceptionalSixEmpty
import ExceptionalRecognition5453
import ExceptionalBlocks5453
import DenseSixRetained

namespace Erdos132.FieldTables.Exceptional
open Leaves Signature Signature.Data
open Erdos132.FieldTables.CatalogueWord (GlobalRootExcluded Listed word)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem reject5453 (m : Fin 6) (t : Nat) (h : t∈accepted5453 m.val) :
    ∃ st,Blocked 6 (one 6 word5453 st) ∧
      ∀ i : Fin 6,Leaves.digit 3 st i.val=spoke m.val t i.val := by
  fin_cases m
  · change t∈[341,420] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h
    · subst t
      exact ⟨37452,Leaves.Data.blocked357,by decide +kernel⟩
    · subst t
      exact ⟨42052,Leaves.Data.blocked356,by decide +kernel⟩
  · change t∈[341,600] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h
    · subst t
      exact ⟨37473,Leaves.Data.blocked353,by decide +kernel⟩
    · subst t
      exact ⟨70304,Leaves.Data.blocked346,by decide +kernel⟩
  · change t∈[341,537] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h
    · subst t
      exact ⟨37641,Leaves.Data.blocked350,by decide +kernel⟩
    · subst t
      exact ⟨66321,Leaves.Data.blocked352,by decide +kernel⟩
  · change t∈[150,341] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h
    · subst t
      exact ⟨10314,Leaves.Data.blocked355,by decide +kernel⟩
    · subst t
      exact ⟨38985,Leaves.Data.blocked349,by decide +kernel⟩
  · change t∈[341,390] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h
    · subst t
      exact ⟨49737,Leaves.Data.blocked348,by decide +kernel⟩
    · subst t
      exact ⟨50186,Leaves.Data.blocked354,by decide +kernel⟩
  · change t∈[297,341] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h
    · subst t
      exact ⟨135313,Leaves.Data.blocked351,by decide +kernel⟩
    · subst t
      exact ⟨135753,Leaves.Data.blocked347,by decide +kernel⟩

theorem maximum_excluded_5453 : GlobalRootExcluded 6 (word 6 ⟨5453,by decide⟩) := by
  have same : word 6 ⟨5453,by decide⟩=word5453 := by decide +kernel
  rw [same]
  apply six_empty (accepted:=accepted5453) ?_ (by decide +kernel) recognize_5453 reject5453
  intro d physical
  obtain ⟨j,lo,hi,e⟩ := Erdos132.DenseSixRetained.physical d physical
  exact ⟨j,Or.inl ⟨rfl,lo,hi⟩,e⟩

end Erdos132.FieldTables.Exceptional
#print axioms Erdos132.FieldTables.Exceptional.maximum_excluded_5453
