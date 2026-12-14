import E128SessionB74a.GPath.Cell
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace E128B74aCellGuard

theorem cell_expanded (rows : List (List ℤ)) (c : GPathKernel.Cell)
    (w : Fin 11 → ℝ) (hc : GPathKernel.check rows c = true)
    (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ r ∈ rows, 0 ≤ ∑ i : Fin 11, (r.getD i.val 0 : ℝ) * w i) :
    ∃ h : Fin 11 → ℝ, (∀ i, 0 ≤ h i ∧ h i ≤ w i) ∧
      (∑ i : Fin 11, h i) = (∑ i : Fin 11, w i) / 2 ∧
      (∃ p : Fin 11, ∀ i, i ≠ p → h i = 0 ∨ h i = w i) ∧
      2 * (h 0 * h 1 + h 1 * h 2 + h 2 * h 3 + h 3 * h 4 + h 0 * h 4 +
        h 1 * h 5 + h 4 * h 5 + h 0 * h 6 + h 2 * h 6 + h 1 * h 7 +
        h 3 * h 7 + h 2 * h 8 + h 4 * h 8 + h 0 * h 9 + h 3 * h 9 +
        h 5 * h 10 + h 6 * h 10 + h 7 * h 10 + h 8 * h 10 + h 9 * h 10) ≤
          (∑ i : Fin 11, w i) ^ 2 / 25 :=
  E128SessionB74a.GPath.checked_cell_sound rows c w hc hw hr

end E128B74aCellGuard

#check E128SessionB74a.GPath.checked_cell_sound
#print axioms E128B74aCellGuard.cell_expanded
#print axioms E128SessionB74a.GPath.twiceEnergy_eval
#print axioms E128SessionB74a.GPath.cell_fields
#print axioms E128SessionB74a.GPath.checked_cell_energy_bound
#print axioms E128SessionB74a.GPath.checked_cell_sound
