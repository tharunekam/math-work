import Init.Data.List.Erase
import Init.Data.List.Lemmas
import Lean.Elab.Tactic.Omega

namespace Erdős142.Hitting

abbrev Rows := List (List Nat)

/-- At least one member of every row is absent from the putative chosen set. -/
def Hits (removed : List Nat) (rows : Rows) : Prop :=
  ∀ edge ∈ rows, ∃ j ∈ edge, j ∈ removed

/-- After deleting the chosen vertex, only constraints not containing it remain. -/
def residual (v : Nat) (rows : Rows) : Rows :=
  rows.filter fun edge => !edge.contains v

theorem residual_hits {removed : List Nat} {edge : List Nat} {rows : Rows}
    (holds : Hits removed (edge :: rows)) (v : Nat) :
    Hits (removed.erase v) (residual v rows) := by
  intro e he
  obtain ⟨origin, untouched⟩ := List.mem_filter.mp he
  obtain ⟨w, member, deleted⟩ := holds e (List.mem_cons_of_mem edge origin)
  have different : w ≠ v := by
    intro same
    subst w
    have denied : v ∉ e := by simpa using untouched
    exact denied member
  exact ⟨w, member, (List.mem_erase_of_ne different).mpr deleted⟩

/-- Branch on deleting one of the vertices of an unhit constraint. The callback
    may close the branch with independently justified packing or capacity bounds. -/
def reject {State : Type} (remove : State → Nat → State)
    (cutoff : State → Nat → Rows → Bool) : Nat → State → Rows → Bool
  | 0, state, rows => cutoff state 0 rows || !rows.isEmpty
  | k+1, state, [] => cutoff state (k+1) []
  | k+1, state, edge::rows =>
    cutoff state (k+1) (edge::rows) ||
      edge.all (fun v => reject remove cutoff k (remove state v) (residual v rows))

/-- Rejection rules out any valid list of deletions within the initial budget.
    Validity can carry the set of still available sites or any other invariant. -/
theorem reject_sound {State : Type} (remove : State → Nat → State)
    (cutoff : State → Nat → Rows → Bool) (Valid : State → List Nat → Prop)
    (remove_valid : ∀ state removed v, Valid state removed → v ∈ removed →
      Valid (remove state v) (removed.erase v))
    (cutoff_sound : ∀ state budget rows removed, cutoff state budget rows = true →
      removed.length ≤ budget → Valid state removed → Hits removed rows → False)
    (budget : Nat) (state : State) (rows : Rows) (removed : List Nat)
    (proof : reject remove cutoff budget state rows = true)
    (short : removed.length ≤ budget) (valid : Valid state removed)
    (holds : Hits removed rows) : False := by
  induction budget generalizing state rows removed with
  | zero =>
    simp only [reject, Bool.or_eq_true] at proof
    rcases proof with close | nonempty
    · exact cutoff_sound state 0 rows removed close short valid holds
    · have empty : removed = [] := List.length_eq_zero_iff.mp (by omega)
      cases rows with
      | nil => simp at nonempty
      | cons e es =>
        obtain ⟨v, _, impossible⟩ := holds e List.mem_cons_self
        simp [empty] at impossible
  | succ k ih =>
    cases rows with
    | nil => exact cutoff_sound state (k+1) [] removed proof short valid holds
    | cons edge rows =>
      simp only [reject, Bool.or_eq_true] at proof
      rcases proof with close | descend
      · exact cutoff_sound state (k+1) _ removed close short valid holds
      · obtain ⟨v, incident, used⟩ := holds edge List.mem_cons_self
        have smaller : (removed.erase v).length ≤ k := by
          rw [List.length_erase_of_mem used]
          omega
        exact ih (remove state v) (residual v rows) (removed.erase v)
          (List.all_eq_true.mp descend v incident) smaller
          (remove_valid state removed v valid used) (residual_hits holds v)

private def noCut (_ : Unit) (_ : Nat) (_ : Rows) := false
private def trivialRemove (_ : Unit) (_ : Nat) := ()

/-- All three edges cannot be hit by one deletion. Two deletions suffice. -/
example : reject trivialRemove noCut 1 () [[0,1],[1,2],[0,2]] = true := by decide +kernel
example : reject trivialRemove noCut 2 () [[0,1],[1,2],[0,2]] = false := by decide +kernel

end Erdős142.Hitting
