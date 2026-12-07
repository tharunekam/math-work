import FieldExceptionalThreeSpokes
import ExceptionalBlocks5469
import ExceptionalRecognition5469

namespace Erdos132.FieldTables.Exceptional
open Leaves Signature Signature.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def pool5469 : List Nat := [42720,67353,6362,143499,115219,111684]

theorem singles5469 (m : Fin 6) (t : Nat) (used : t∈accepted5469 m.val) :
    SingleAlternatives 6 word5469 m t pool5469 := by
  fin_cases m
  · change t∈[996] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    subst t
    exact ⟨111684,Or.inr (by decide +kernel),by decide +kernel⟩
  · change t∈[444] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    subst t
    exact ⟨42720,Or.inr (by decide +kernel),by decide +kernel⟩
  · change t∈[573] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    subst t
    exact ⟨67353,Or.inr (by decide +kernel),by decide +kernel⟩
  · change t∈[126] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    subst t
    exact ⟨6362,Or.inr (by decide +kernel),by decide +kernel⟩
  · change t∈[843] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    subst t
    exact ⟨115219,Or.inr (by decide +kernel),by decide +kernel⟩
  · change t∈[807] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    subst t
    exact ⟨143499,Or.inr (by decide +kernel),by decide +kernel⟩
#print axioms singles5469
end Erdos132.FieldTables.Exceptional
