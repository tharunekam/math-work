import E128SessionB74a.GPath.Action
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace E128B74aActionGuard

theorem action_expanded (rows : List (List ℤ)) (a : GPathKernel.Action)
    (w : Fin 11 → ℝ) (hc : GPathKernel.checkAction rows a = true)
    (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ r ∈ rows, 0 ≤ ∑ i : Fin 11, (r.getD i.val 0 : ℝ) * w i) :
    (∀ i, 0 ≤ E128SessionB74a.GPath.takeHalf a w i ∧
      E128SessionB74a.GPath.takeHalf a w i ≤ w i) ∧
    (∑ i : Fin 11, E128SessionB74a.GPath.takeHalf a w i) =
      (∑ i : Fin 11, w i) / 2 ∧
    (∃ p : Fin 11, ∀ i, i ≠ p →
      E128SessionB74a.GPath.takeHalf a w i = 0 ∨
      E128SessionB74a.GPath.takeHalf a w i = w i) :=
  E128SessionB74a.GPath.checked_action_sound rows a w hc hw hr

theorem taken_expanded (a : GPathKernel.Action) (w : Fin 11 → ℝ) (i : Fin 11) :
    (∑ j : Fin 11, (GPathKernel.taken a i.val j.val : ℝ) * w j) =
      2 * E128SessionB74a.GPath.takeHalf a w i :=
  E128SessionB74a.GPath.taken_eval a w i

end E128B74aActionGuard

#check E128SessionB74a.GPath.checked_action_sound
#print axioms E128B74aActionGuard.action_expanded
#print axioms E128B74aActionGuard.taken_expanded
#print axioms E128SessionB74a.GPath.evalForm_one_const
#print axioms E128SessionB74a.GPath.selectedMass_eq_sum
#print axioms E128SessionB74a.GPath.lower_eval
#print axioms E128SessionB74a.GPath.upper_eval
#print axioms E128SessionB74a.GPath.action_fields
#print axioms E128SessionB74a.GPath.takeHalf_mass
#print axioms E128SessionB74a.GPath.takeHalf_extreme
#print axioms E128SessionB74a.GPath.takeHalf_capacity
#print axioms E128SessionB74a.GPath.taken_eval
#print axioms E128SessionB74a.GPath.checked_action_sound
