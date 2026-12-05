import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Lean.Elab.Tactic.Omega

namespace TableauFleet

/-- For two Boolean tests on each position, count both endpoints and the
backward transitions. Each position contributes one, plus an extra unit
precisely on a forward transition. -/
theorem boundarySwitchCount {α : Type*} (s : Finset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] :
    (s.filter q).card + (s.filter (fun i => ¬p i)).card +
        (s.filter (fun i => p i ∧ ¬q i)).card =
      s.card + (s.filter (fun i => ¬p i ∧ q i)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    by_cases hp : p i <;> by_cases hq : q i <;>
      simp [Finset.filter_insert, hi, hp, hq] at * <;> omega

/-- At positive distance d, hooks of a shape and its rotated complement
give the two opposite kinds of boundary transition. -/
theorem boundaryDistanceCount (L d : ℕ) (V : Finset ℕ) :
    ((Finset.range (L-d)).filter (fun i => i+d ∈ V)).card +
      ((Finset.range (L-d)).filter (fun i => i ∉ V)).card +
      ((Finset.range (L-d)).filter (fun i => i ∈ V ∧ i+d ∉ V)).card =
    L-d + ((Finset.range (L-d)).filter (fun i => i ∉ V ∧ i+d ∈ V)).card := by
  simpa only [Finset.card_range] using
    boundarySwitchCount (Finset.range (L-d)) (fun i => i ∈ V) (fun i => i+d ∈ V)

end TableauFleet
