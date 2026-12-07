import FieldExceptionalSeven
import ExceptionalRecognition5471
import ExceptionalBlocks5471
import AmalgamationLevel7

namespace Erdos132.FieldTables.Exceptional
open Leaves Signature Signature.Data
open Erdos132.FieldTables.CatalogueWord (GlobalRootExcluded Listed word)
open Erdos132.Coverage.Catalogue (Id)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem reject5471 (m : Fin 7) (t : Nat) (h : t∈accepted5471 m.val) :
    ∃ st,Blocked 7 (one 7 word5471 st) ∧
      ∀ i : Fin 7,Leaves.digit 3 st i.val=spoke m.val t i.val := by
  fin_cases m
  · change t∈[0,2730] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h
    · subst t
      exact ⟨4,Leaves.Data.blocked439,by decide +kernel⟩
    · subst t
      exact ⟨599188,Leaves.Data.blocked440,by decide +kernel⟩
  · change t∈[164] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨9312,Leaves.Data.blocked438,by decide +kernel⟩
  · change t∈[2564] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨590088,Leaves.Data.blocked435,by decide +kernel⟩
  · change t∈[392] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨43024,Leaves.Data.blocked437,by decide +kernel⟩
  · change t∈[1160] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨279568,Leaves.Data.blocked436,by decide +kernel⟩
  · change t∈[2144] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨656000,Leaves.Data.blocked434,by decide +kernel⟩
  · change t∈[2336] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨1118336,Leaves.Data.blocked433,by decide +kernel⟩

theorem maximum_excluded_5471 : GlobalRootExcluded 7 (word 7 ⟨5471,by decide⟩) := by
  have same : word 7 ⟨5471,by decide⟩=word5471 := by decide +kernel
  rw [same]
  apply seven_excluded (accepted:=accepted5471) ?_ (by decide +kernel) recognize_5471 reject5471
  intro d physical
  obtain ⟨j,lo,hi,e⟩ := Erdos132.Amalgamation.seven_models d physical
  exact ⟨j,Or.inr (Or.inl ⟨rfl,lo,hi⟩),e⟩

end Erdos132.FieldTables.Exceptional
#print axioms Erdos132.FieldTables.Exceptional.maximum_excluded_5471
