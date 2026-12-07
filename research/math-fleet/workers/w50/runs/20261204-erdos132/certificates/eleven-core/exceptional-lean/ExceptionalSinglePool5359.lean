import FieldExceptionalThreeSpokes
import ExceptionalBlocks5359
import ExceptionalRecognition5359

namespace Erdos132.FieldTables.Exceptional
open Leaves Signature Signature.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def pool5359 : List Nat := [139393,81937]

theorem singles5359 (m : Fin 6) (t : Nat) (used : t∈accepted5359 m.val) :
    SingleAlternatives 6 word5359 m t pool5359 := by
  fin_cases m
  · change t∈[0,37] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with used|used
    · subst t
      exact ⟨4,Or.inl Leaves.Data.blocked012,by decide +kernel⟩
    · subst t
      exact ⟨1100,Or.inl Leaves.Data.blocked013,by decide +kernel⟩
  · change t∈[36,516] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with used|used
    · subst t
      exact ⟨1120,Or.inl Leaves.Data.blocked011,by decide +kernel⟩
    · subst t
      exact ⟨65632,Or.inl Leaves.Data.blocked010,by decide +kernel⟩
  · change t∈[36,132] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with used|used
    · subst t
      exact ⟨1288,Or.inl Leaves.Data.blocked007,by decide +kernel⟩
    · subst t
      exact ⟨8456,Or.inl Leaves.Data.blocked006,by decide +kernel⟩
  · change t∈[20,160,320,520] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with used|used|used|used
    · subst t
      exact ⟨2120,Or.inl Leaves.Data.blocked005,by decide +kernel⟩
    · subst t
      exact ⟨10368,Or.inl Leaves.Data.blocked002,by decide +kernel⟩
    · subst t
      exact ⟨38912,Or.inl Leaves.Data.blocked000,by decide +kernel⟩
    · subst t
      exact ⟨67600,Or.inl Leaves.Data.blocked009,by decide +kernel⟩
  · change t∈[148,352,521] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with used|used|used
    · subst t
      exact ⟨17480,Or.inl Leaves.Data.blocked004,by decide +kernel⟩
    · subst t
      exact ⟨49792,Or.inl Leaves.Data.blocked001,by decide +kernel⟩
    · subst t
      exact ⟨81937,Or.inr (by decide +kernel),by decide +kernel⟩
  · change t∈[148,328,545] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with used|used|used
    · subst t
      exact ⟨132168,Or.inl Leaves.Data.blocked003,by decide +kernel⟩
    · subst t
      exact ⟨135696,Or.inl Leaves.Data.blocked008,by decide +kernel⟩
    · subst t
      exact ⟨139393,Or.inr (by decide +kernel),by decide +kernel⟩
#print axioms singles5359
end Erdos132.FieldTables.Exceptional
