import E128SessionB74a.GPath.Capacity
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace E128B74aCapacityGuard

theorem capacity_expanded (rows : List (List ℤ))
    (c : GPathKernel.Capacity) (target : ℕ → ℤ) (w : Fin 11 → ℝ)
    (hc : GPathKernel.checkCap rows c target = true)
    (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ r ∈ rows, 0 ≤ ∑ i : Fin 11, (r.getD i.val 0 : ℝ) * w i) :
    0 ≤ ∑ i : Fin 11, (target i.val : ℝ) * w i :=
  E128SessionB74a.GPath.checked_capacity_sound rows c target w hc hw hr

end E128B74aCapacityGuard
#check E128SessionB74a.GPath.checked_capacity_sound
#print axioms E128B74aCapacityGuard.capacity_expanded

#print axioms GPathKernel.independent_check
#print axioms E128SessionB74a.GPath.evalForm_congr
#print axioms E128SessionB74a.GPath.evalForm_zero
#print axioms E128SessionB74a.GPath.evalForm_add
#print axioms E128SessionB74a.GPath.evalForm_sub
#print axioms E128SessionB74a.GPath.evalForm_neg
#print axioms E128SessionB74a.GPath.evalForm_smul
#print axioms E128SessionB74a.GPath.evalForm_const
#print axioms E128SessionB74a.GPath.evalForm_one
#print axioms E128SessionB74a.GPath.evalForm_list_sum
#print axioms E128SessionB74a.GPath.evalForm_mono
#print axioms E128SessionB74a.GPath.evalRow_map_neg
#print axioms E128SessionB74a.GPath.rowsHold_append
#print axioms E128SessionB74a.GPath.rowsHold_append_singleton
#print axioms E128SessionB74a.GPath.evalForm_entry
#print axioms E128SessionB74a.GPath.entry_nonneg
#print axioms E128SessionB74a.GPath.sum_map_nonneg
#print axioms E128SessionB74a.GPath.checked_capacity_sound
