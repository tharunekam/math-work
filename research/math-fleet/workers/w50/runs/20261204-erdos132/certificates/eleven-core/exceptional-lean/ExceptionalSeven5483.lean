import FieldExceptionalSeven
import ExceptionalRecognition5483
import ExceptionalBlocks5483
import AmalgamationLevel7

namespace Erdos132.FieldTables.Exceptional
open Leaves Signature Signature.Data
open Erdos132.FieldTables.CatalogueWord (GlobalRootExcluded Listed word)
open Erdos132.Coverage.Catalogue (Id)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem reject5483 (m : Fin 7) (t : Nat) (h : t∈accepted5483 m.val) :
    ∃ st,Blocked 7 (one 7 word5483 st) ∧
      ∀ i : Fin 7,Leaves.digit 3 st i.val=spoke m.val t i.val := by
  fin_cases m
  · change t∈[1680] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨336388,Leaves.Data.blocked447,by decide +kernel⟩
  · change t∈[2436] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨565344,Leaves.Data.blocked442,by decide +kernel⟩
  · change t∈[612] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨70920,Leaves.Data.blocked441,by decide +kernel⟩
  · change t∈[2145] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨530561,Leaves.Data.blocked443,by decide +kernel⟩
  · change t∈[90] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨16978,Leaves.Data.blocked446,by decide +kernel⟩
  · change t∈[1062] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨393354,Leaves.Data.blocked445,by decide +kernel⟩
  · change t∈[1161] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨1082385,Leaves.Data.blocked444,by decide +kernel⟩

theorem maximum_excluded_5483 : GlobalRootExcluded 7 (word 7 ⟨5483,by decide⟩) := by
  have same : word 7 ⟨5483,by decide⟩=word5483 := by decide +kernel
  rw [same]
  apply seven_excluded (accepted:=accepted5483) ?_ (by decide +kernel) recognize_5483 reject5483
  intro d physical
  obtain ⟨j,lo,hi,e⟩ := Erdos132.Amalgamation.seven_models d physical
  exact ⟨j,Or.inr (Or.inl ⟨rfl,lo,hi⟩),e⟩

end Erdos132.FieldTables.Exceptional
#print axioms Erdos132.FieldTables.Exceptional.maximum_excluded_5483
