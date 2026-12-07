import FieldExceptionalThreeSpokes
import ExceptionalBlocks5364
import ExceptionalRecognition5364

namespace Erdos132.FieldTables.Exceptional
open Leaves Signature Signature.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def pool5364 : List Nat := [135817,49745,38986]

theorem singles5364 (m : Fin 6) (t : Nat) (used : t∈accepted5364 m.val) :
    SingleAlternatives 6 word5364 m t pool5364 := by
  fin_cases m
  · change t∈[320] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    subst t
    exact ⟨36868,Or.inl Leaves.Data.blocked023,by decide +kernel⟩
  · change t∈[272] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    subst t
    exact ⟨33312,Or.inl Leaves.Data.blocked020,by decide +kernel⟩
  · change t∈[80] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    subst t
    exact ⟨4864,Or.inl Leaves.Data.blocked018,by decide +kernel⟩
  · change t∈[342,660] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with used|used
    · subst t
      exact ⟨38986,Or.inr (by decide +kernel),by decide +kernel⟩
    · subst t
      exact ⟨75848,Or.inl Leaves.Data.blocked019,by decide +kernel⟩
  · change t∈[345,657] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with used|used
    · subst t
      exact ⟨49745,Or.inr (by decide +kernel),by decide +kernel⟩
    · subst t
      exact ⟨83009,Or.inl Leaves.Data.blocked021,by decide +kernel⟩
  · change t∈[357,645] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with used|used
    · subst t
      exact ⟨135817,Or.inr (by decide +kernel),by decide +kernel⟩
    · subst t
      exact ⟨140297,Or.inl Leaves.Data.blocked022,by decide +kernel⟩
#print axioms singles5364
end Erdos132.FieldTables.Exceptional
