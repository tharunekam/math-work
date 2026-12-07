import FieldExceptionalThreeSpokes
import ExceptionalBlocks5370
import ExceptionalRecognition5370

namespace Erdos132.FieldTables.Exceptional
open Leaves Signature Signature.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def pool5370 : List Nat := [34952,6224,131713,16913,135234,49162]

theorem singles5370 (m : Fin 6) (t : Nat) (used : t∈accepted5370 m.val) :
    SingleAlternatives 6 word5370 m t pool5370 := by
  fin_cases m
  · change t∈[16] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    subst t
    exact ⟨516,Or.inl Leaves.Data.blocked041,by decide +kernel⟩
  · change t∈[256] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    subst t
    exact ⟨32800,Or.inl Leaves.Data.blocked039,by decide +kernel⟩
  · change t∈[64] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    subst t
    exact ⟨4352,Or.inl Leaves.Data.blocked037,by decide +kernel⟩
  · change t∈[88,292,641] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with used|used|used
    · subst t
      exact ⟨6224,Or.inr (by decide +kernel),by decide +kernel⟩
    · subst t
      exact ⟨34952,Or.inr (by decide +kernel),by decide +kernel⟩
    · subst t
      exact ⟨75777,Or.inl Leaves.Data.blocked040,by decide +kernel⟩
  · change t∈[73,262,656] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with used|used|used
    · subst t
      exact ⟨16913,Or.inr (by decide +kernel),by decide +kernel⟩
    · subst t
      exact ⟨49162,Or.inr (by decide +kernel),by decide +kernel⟩
    · subst t
      exact ⟨83008,Or.inl Leaves.Data.blocked036,by decide +kernel⟩
  · change t∈[97,274,644] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with used|used|used
    · subst t
      exact ⟨131713,Or.inr (by decide +kernel),by decide +kernel⟩
    · subst t
      exact ⟨135234,Or.inr (by decide +kernel),by decide +kernel⟩
    · subst t
      exact ⟨140296,Or.inl Leaves.Data.blocked038,by decide +kernel⟩
#print axioms singles5370
end Erdos132.FieldTables.Exceptional
