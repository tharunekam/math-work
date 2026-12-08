import Hitting
import Init.Data.List.Range
import Init.Data.List.Nat.Range

namespace Erdős142.PhysicalEdges

/-- A chosen set has no four equally spaced sites inside the physical interval. -/
def Free (s : Nat → Bool) (n : Nat) : Prop :=
  ∀ a d, 0 < d → a + 3*d < n →
    s a = true → s (a+d) = true → s (a+2*d) = true → s (a+3*d) = true → False

def terms (a d : Nat) : List Nat := [a, a+d, a+2*d, a+3*d]

/-- Cross-boundary constraints are recorded in coordinates local to the right half. -/
def rightRow (width a d : Nat) : List Nat :=
  ((terms a d).filter (fun j => decide (width ≤ j))).map (fun j => j-width)

def missing (s : Nat → Bool) (width right : Nat) : List Nat :=
  (List.range right).filter (fun j => !s (width+j))

/-- Every induced right row is hit by an absent right site of the physical board. -/
theorem rightRow_hit {s : Nat → Bool} {width right a d : Nat}
    (hf : Free s (width+right)) (positive : 0 < d) (inside : a+3*d < width+right)
    (fixed : ∀ j ∈ terms a d, j < width → s j = true) :
    ∃ j ∈ rightRow width a d, j ∈ missing s width right := by
  have absent : ∃ j ∈ terms a d, s j = false := by
    apply Classical.byContradiction
    intro h
    have allChosen : ∀ j ∈ terms a d, s j = true := by
      intro j hj
      cases val : s j with
      | false => exact False.elim (h ⟨j, hj, val⟩)
      | true => rfl
    exact hf a d positive inside
      (allChosen a (by simp [terms])) (allChosen (a+d) (by simp [terms]))
      (allChosen (a+2*d) (by simp [terms])) (allChosen (a+3*d) (by simp [terms]))
  obtain ⟨j, member, off⟩ := absent
  have rightSide : width ≤ j := by
    by_cases le : width ≤ j
    · exact le
    · have on := fixed j member (by omega)
      simp [off] at on
  have bound : j ≤ a+3*d := by
    simp [terms] at member
    rcases member with rfl | rfl | rfl | rfl <;> omega
  refine ⟨j-width, ?_, ?_⟩
  · apply List.mem_map.mpr
    exact ⟨j, List.mem_filter.mpr ⟨member, by simpa using rightSide⟩, rfl⟩
  · apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by omega), ?_⟩
    have cancel : width+(j-width) = j := by omega
    simp [cancel,off]

/-- A family of cross or all-right progressions induces a hitting-set instance. -/
theorem missing_hits {s : Nat → Bool} {width right : Nat} {progressions : List (Nat × Nat)}
    (hf : Free s (width+right))
    (valid : ∀ e ∈ progressions, 0 < e.2 ∧ e.1+3*e.2 < width+right ∧
      ∀ j ∈ terms e.1 e.2, j < width → s j = true) :
    Hitting.Hits (missing s width right)
      (progressions.map (fun e => rightRow width e.1 e.2)) := by
  intro row hr
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hd, within, prescribed⟩ := valid e he
  exact rightRow_hit hf hd within prescribed

end Erdős142.PhysicalEdges
