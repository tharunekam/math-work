import FieldExceptionalThreeSpokes
import ExceptionalBlocks5373
import ExceptionalRecognition5373

namespace Erdos132.FieldTables.Exceptional
open Leaves Signature Signature.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def pool5373 : List Nat := [139394,81938,1100]

theorem singles5373 (m : Fin 6) (t : Nat) (used : t∈accepted5373 m.val) :
    SingleAlternatives 6 word5373 m t pool5373 := by
  fin_cases m
  · change t∈[16,37] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with used|used
    · subst t
      exact ⟨516,Or.inl Leaves.Data.blocked110,by decide +kernel⟩
    · subst t
      exact ⟨1100,Or.inr (by decide +kernel),by decide +kernel⟩
  · change t∈[516] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    subst t
    exact ⟨65632,Or.inl Leaves.Data.blocked108,by decide +kernel⟩
  · change t∈[132] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    subst t
    exact ⟨8456,Or.inl Leaves.Data.blocked106,by decide +kernel⟩
  · change t∈[641] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    subst t
    exact ⟨75777,Or.inl Leaves.Data.blocked109,by decide +kernel⟩
  · change t∈[522,672] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with used|used
    · subst t
      exact ⟨81938,Or.inr (by decide +kernel),by decide +kernel⟩
    · subst t
      exact ⟨83072,Or.inl Leaves.Data.blocked105,by decide +kernel⟩
  · change t∈[546,648] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with used|used
    · subst t
      exact ⟨139394,Or.inr (by decide +kernel),by decide +kernel⟩
    · subst t
      exact ⟨140304,Or.inl Leaves.Data.blocked107,by decide +kernel⟩
#print axioms singles5373
end Erdos132.FieldTables.Exceptional
