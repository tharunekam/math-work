import FieldExceptionalThreeSpokes
import ExceptionalBlocks5450
import ExceptionalRecognition5450

namespace Erdos132.FieldTables.Exceptional
open Leaves Signature Signature.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def pool5450 : List Nat := [144602,115930,115403,145043,116371,143387,34452]

theorem singles5450 (m : Fin 6) (t : Nat) (used : t∈accepted5450 m.val) :
    SingleAlternatives 6 word5450 m t pool5450 := by
  fin_cases m
  · change t∈[100,314] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with used|used
    · subst t
      exact ⟨5188,Or.inl Leaves.Data.blocked242,by decide +kernel⟩
    · subst t
      exact ⟨34452,Or.inr (by decide +kernel),by decide +kernel⟩
  · change t∈[216] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    subst t
    exact ⟨12960,Or.inl Leaves.Data.blocked238,by decide +kernel⟩
  · change t∈[841] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    subst t
    exact ⟨102673,Or.inl Leaves.Data.blocked239,by decide +kernel⟩
  · change t∈[966] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    subst t
    exact ⟨112650,Or.inl Leaves.Data.blocked241,by decide +kernel⟩
  · change t∈[887,958,989,1003] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with used|used|used|used
    · subst t
      exact ⟨115403,Or.inr (by decide +kernel),by decide +kernel⟩
    · subst t
      exact ⟨115930,Or.inr (by decide +kernel),by decide +kernel⟩
    · subst t
      exact ⟨116313,Or.inl Leaves.Data.blocked240,by decide +kernel⟩
    · subst t
      exact ⟨116371,Or.inr (by decide +kernel),by decide +kernel⟩
  · change t∈[783,958,1003,1008] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with used|used|used|used
    · subst t
      exact ⟨143387,Or.inr (by decide +kernel),by decide +kernel⟩
    · subst t
      exact ⟨144602,Or.inr (by decide +kernel),by decide +kernel⟩
    · subst t
      exact ⟨145043,Or.inr (by decide +kernel),by decide +kernel⟩
    · subst t
      exact ⟨145088,Or.inl Leaves.Data.blocked237,by decide +kernel⟩
#print axioms singles5450
end Erdos132.FieldTables.Exceptional
