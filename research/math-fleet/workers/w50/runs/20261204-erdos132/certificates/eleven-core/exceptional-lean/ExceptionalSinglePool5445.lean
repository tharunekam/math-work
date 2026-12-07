import FieldExceptionalThreeSpokes
import ExceptionalBlocks5445
import ExceptionalRecognition5445

namespace Erdos132.FieldTables.Exceptional
open Leaves Signature Signature.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def pool5445 : List Nat := [139273,81929,75785,73993,73761,73740]

theorem singles5445 (m : Fin 6) (t : Nat) (used : t∈accepted5445 m.val) :
    SingleAlternatives 6 word5445 m t pool5445 := by
  fin_cases m
  · change t∈[548,641] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with used|used
    · subst t
      exact ⟨66628,Or.inl Leaves.Data.blocked161,by decide +kernel⟩
    · subst t
      exact ⟨73740,Or.inr (by decide +kernel),by decide +kernel⟩
  · change t∈[152,641] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with used|used
    · subst t
      exact ⟨8864,Or.inl Leaves.Data.blocked157,by decide +kernel⟩
    · subst t
      exact ⟨73761,Or.inr (by decide +kernel),by decide +kernel⟩
  · change t∈[105,645] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with used|used
    · subst t
      exact ⟨5393,Or.inl Leaves.Data.blocked158,by decide +kernel⟩
    · subst t
      exact ⟨73993,Or.inr (by decide +kernel),by decide +kernel⟩
  · change t∈[294,645] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with used|used
    · subst t
      exact ⟨34954,Or.inl Leaves.Data.blocked160,by decide +kernel⟩
    · subst t
      exact ⟨75785,Or.inr (by decide +kernel),by decide +kernel⟩
  · change t∈[280,517] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with used|used
    · subst t
      exact ⟨49232,Or.inl Leaves.Data.blocked156,by decide +kernel⟩
    · subst t
      exact ⟨81929,Or.inr (by decide +kernel),by decide +kernel⟩
  · change t∈[322,517] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with used|used
    · subst t
      exact ⟨135682,Or.inl Leaves.Data.blocked159,by decide +kernel⟩
    · subst t
      exact ⟨139273,Or.inr (by decide +kernel),by decide +kernel⟩
#print axioms singles5445
end Erdos132.FieldTables.Exceptional
