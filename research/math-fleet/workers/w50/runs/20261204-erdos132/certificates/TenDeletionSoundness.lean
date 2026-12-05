module
public import TenDeletionBudget
public import Init.Data.List.Count
public section

namespace Erdos132.TenDeletionBudget

@[expose] def hist (xs : List Vertex) (f : Vertex → Colour) (c : Colour) : Nat :=
  (xs.filter (fun i => f i == c)).length

private theorem cases_colour : ∀ r : Colour, r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by decide
private theorem contains_colour : ∀ r : Colour, r ∈ colours := by decide

theorem hist_total (xs : List Vertex) (f : Vertex → Colour) :
    hist xs f 0 + hist xs f 1 + hist xs f 2 + hist xs f 3 = xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rcases cases_colour (f i) with h | h | h | h <;>
      simp only [hist, List.filter_cons] at * <;> simp [h] <;> omega

theorem viable_of_assignment (m : Colour) (f : Vertex → Colour)
    (good : ∀ i, allowed (squareTotal (afterDelete m (hist vertices f) i (f i))) = true) :
    viable m (hist vertices f) = true := by
  let v := hist vertices f
  have possible_at (i : Vertex) : possible m v i (f i) = true := by
    have positive : 0 < v (f i) := by
      apply List.length_pos_of_mem (a := i)
      exact List.mem_filter.mpr ⟨by simp [vertices], by simp⟩
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true positive, good i⟩
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro i _
    exact List.any_eq_true.mpr ⟨f i, contains_colour _, possible_at i⟩
  · apply List.all_eq_true.mpr
    intro r _
    apply decide_eq_true
    have implication : ∀ i ∈ vertices, forced m v r i = true → (f i == r) = true := by
      intro i _ fixed
      have test := List.all_eq_true.mp fixed (f i) (contains_colour _)
      simpa only [possible_at i, Bool.not_true, Bool.or_false] using test
    have bound := List.countP_mono_left (l := vertices) (p := forced m v r)
      (q := fun i => f i == r) implication
    simpa only [List.countP_eq_length_filter, v, hist] using bound

/-- Every assignment of nine new edges breaks the necessary square-total
condition in at least one of the nine old-vertex deletions. -/
theorem no_extension (m : Colour) (f : Vertex → Colour) :
    ¬ (∀ i, allowed (squareTotal (afterDelete m (hist vertices f) i (f i))) = true) := by
  intro good
  have total : hist vertices f 0 + hist vertices f 1 + hist vertices f 2 + hist vertices f 3 = 9 := by
    simpa only [vertices, List.length_finRange] using hist_total vertices f
  have no := no_viable m (hist vertices f) total
  rw [viable_of_assignment m f good] at no
  contradiction

end Erdos132.TenDeletionBudget

#print axioms Erdos132.TenDeletionBudget.hist_total
#print axioms Erdos132.TenDeletionBudget.viable_of_assignment
#print axioms Erdos132.TenDeletionBudget.no_extension
