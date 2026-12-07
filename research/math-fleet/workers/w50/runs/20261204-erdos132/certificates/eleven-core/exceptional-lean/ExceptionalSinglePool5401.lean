import FieldExceptionalThreeSpokes
import ExceptionalBlocks5401
import ExceptionalRecognition5401

namespace Erdos132.FieldTables.Exceptional
open Leaves Signature Signature.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def pool5401 : List Nat := [10010,99491,78036]

theorem singles5401 (m : Fin 6) (t : Nat) (used : t∈accepted5401 m.val) :
    SingleAlternatives 6 word5401 m t pool5401 := by
  fin_cases m
  · change t∈[718,912] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with used|used
    · subst t
      exact ⟨78036,Or.inr (by decide +kernel),by decide +kernel⟩
    · subst t
      exact ⟨107012,Or.inl Leaves.Data.blocked130,by decide +kernel⟩
  · change t∈[624,811] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with used|used
    · subst t
      exact ⟨71200,Or.inl Leaves.Data.blocked126,by decide +kernel⟩
    · subst t
      exact ⟨99491,Or.inr (by decide +kernel),by decide +kernel⟩
  · change t∈[190,480] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with used|used
    · subst t
      exact ⟨10010,Or.inr (by decide +kernel),by decide +kernel⟩
    · subst t
      exact ⟨46336,Or.inl Leaves.Data.blocked125,by decide +kernel⟩
  · change t∈[365] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    subst t
    exact ⟨39065,Or.inl Leaves.Data.blocked127,by decide +kernel⟩
  · change t∈[374] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    subst t
    exact ⟨49866,Or.inl Leaves.Data.blocked128,by decide +kernel⟩
  · change t∈[347] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    subst t
    exact ⟨135763,Or.inl Leaves.Data.blocked129,by decide +kernel⟩
#print axioms singles5401
end Erdos132.FieldTables.Exceptional
