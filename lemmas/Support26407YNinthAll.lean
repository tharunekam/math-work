prelude
import Support26407YNinthAlternatives
import Support26407BCDESuccessor
import Support26407BCDEPhysical
import Support26407PredecessorConclusion

namespace Support26407YNinthAll
open Support26407DirectMasks Support26407PredecessorForcing Support26407PackingPhysical

/-- The four further primes appearing after the five named Y configurations. -/
def successors : List Nat := [90424351,85983067,69291967,177507853]

/-- Every listed successor is outside both the seventeen anchors and the six mask names. -/
theorem outside {q : Nat} (hq : q ∈ successors) : q ∉ anchors .y ∧ q ∉ names .y := by
  simp only [successors, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel

/-- All five permitted physical masks yield one of the four further ordinary primes. -/
theorem successor_of_actual_mask {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (base : anchors .y ⊆ V) (classified : actual .y V ∈ Support26407PackingRows.candidates .y) :
    90424351 ∈ V ∨ 85983067 ∈ V ∨ 69291967 ∈ V ∨ 177507853 ∈ V := by
  by_cases leading : 10747903 ∈ V
  · exact Or.inr (Support26407YNinthAlternatives.of_actual_mask h base classified leading)
  · obtain ⟨_,b,c,d,e,_⟩ := Support26407BCDEPhysical.of_actual_mask classified leading
    exact Or.inl (Support26407BCDESuccessor.force90424351 h base b c d e)

/-- Exhibit a genuinely new ordinary prime and count it together with all
seventeen anchors and the four selected mask names. -/
theorem of_actual_mask {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (base : anchors .y ⊆ V) (classified : actual .y V ∈ Support26407PackingRows.candidates .y) :
    (∃ q ∈ successors, q ∈ V ∧ q ∉ anchors .y ∧ q ∉ names .y) ∧ 22 ≤ V.length := by
  have choose : ∃ q ∈ successors, q ∈ V := by
    rcases successor_of_actual_mask h base classified with h₁ | h₂ | h₃ | h₄
    · exact ⟨90424351, by decide, h₁⟩
    · exact ⟨85983067, by decide, h₂⟩
    · exact ⟨69291967, by decide, h₃⟩
    · exact ⟨177507853, by decide, h₄⟩
  obtain ⟨q,hq,mem⟩ := choose
  have disjoint := outside hq
  refine ⟨⟨q,hq,mem,disjoint⟩, ?_⟩
  have known := actual_fields .y V base
  have selected_eq : selected .y (actual .y V) = (names .y).filter (fun p => V.contains p) :=
    Support26407PhysicalMask.choose_encode _ _
  have fresh : q ∉ anchors .y ++ selected .y (actual .y V) := by
    intro hx
    rcases List.mem_append.mp hx with left | right
    · exact disjoint.1 left
    · rw [selected_eq] at right
      exact disjoint.2 (List.mem_filter.mp right).1
  have nodup := List.nodup_cons.mpr ⟨fresh,known.1⟩
  have subset : q :: (anchors .y ++ selected .y (actual .y V)) ⊆ V := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | tail
    · exact mem
    · exact known.2 tail
  have four_rows : (Support26407PackingRows.candidates .y).all
      (fun m => decide ((selected .y m).length = 4)) = true := by decide +kernel
  have four := of_decide_eq_true (List.all_eq_true.mp four_rows _ classified)
  have seventeen : (anchors .y).length = 17 := by decide +kernel
  simpa only [List.length_cons, List.length_append, four, seventeen] using nodup.length_le_of_subset subset

/-- The genuine fourteen-prime initial Y list suffices for the complete
new-prime disjunction, its separation, and the lower bound of 22. -/
theorem of_initial {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (initial : Support26407PredecessorConclusion.initial .y ⊆ V) :
    (90424351 ∈ V ∨ 85983067 ∈ V ∨ 69291967 ∈ V ∨ 177507853 ∈ V) ∧
    (∃ q ∈ successors, q ∈ V ∧ q ∉ anchors .y ∧ q ∉ names .y) ∧ 22 ≤ V.length := by
  have base := Support26407PredecessorConclusion.anchors_from_initial .y h initial
  have classified := Support26407PredecessorConclusion.physical_masks .y h initial
  exact ⟨successor_of_actual_mask h base classified, of_actual_mask h base classified⟩

#print axioms of_initial
#print axioms outside
#print axioms successor_of_actual_mask
#print axioms of_actual_mask
end Support26407YNinthAll
