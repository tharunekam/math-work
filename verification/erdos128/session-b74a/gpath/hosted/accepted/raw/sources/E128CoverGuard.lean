import E128SessionB74a.GPath.Cover
import E128CapacityGuard
import E128QuadraticGuard
import E128ActionGuard
import E128WeightedGuard
import E128CellGuard

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace E128B74aCoverGuard

theorem cover_expanded (rows : List (List ℤ)) (hc : GPathKernel.Cover rows)
    (w : Fin 11 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ r ∈ rows,
      0 ≤ ∑ i : Fin 11, (r.getD i.val 0 : ℝ) * w i) :
    ∃ h : Fin 11 → ℝ,
      (∀ i, 0 ≤ h i ∧ h i ≤ w i) ∧
      (∑ i : Fin 11, h i) = (∑ i : Fin 11, w i) / 2 ∧
      (∃ p : Fin 11, ∀ i, i ≠ p → h i = 0 ∨ h i = w i) ∧
      2 * (h 0 * h 1 + h 1 * h 2 + h 2 * h 3 + h 3 * h 4 + h 0 * h 4 +
        h 1 * h 5 + h 4 * h 5 + h 0 * h 6 + h 2 * h 6 + h 1 * h 7 +
        h 3 * h 7 + h 2 * h 8 + h 4 * h 8 + h 0 * h 9 + h 3 * h 9 +
        h 5 * h 10 + h 6 * h 10 + h 7 * h 10 + h 8 * h 10 + h 9 * h 10) ≤
          (∑ i : Fin 11, w i) ^ 2 / 25 :=
  E128SessionB74a.GPath.cover_sound rows hc w hw hr

end E128B74aCoverGuard

#print axioms E128SessionB74a.GPath.cover_sound
#print axioms E128B74aCoverGuard.cover_expanded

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
#print axioms E128SessionB74a.GPath.evalQuad_congr
#print axioms E128SessionB74a.GPath.evalQuad_zero
#print axioms E128SessionB74a.GPath.evalQuad_add
#print axioms E128SessionB74a.GPath.evalQuad_smul
#print axioms E128SessionB74a.GPath.evalQuad_neg
#print axioms E128SessionB74a.GPath.evalQuad_sub
#print axioms E128SessionB74a.GPath.evalQuad_list_sum
#print axioms E128SessionB74a.GPath.evalQuad_weighted_list_sum
#print axioms E128SessionB74a.GPath.evalQuad_weighted_nat_list_sum
#print axioms E128SessionB74a.GPath.evalQuad_pairCoeff
#print axioms E128SessionB74a.GPath.evalQuad_mass_sq
#print axioms E128SessionB74a.GPath.evalQuad_scaled_mass_sq
#print axioms E128SessionB74a.GPath.evalQuad_pairCoeff_nonneg
#print axioms E128SessionB74a.GPath.evalQuad_mono
#print axioms E128SessionB74a.GPath.evalQuad_nonneg
#print axioms E128SessionB74a.GPath.evalQuad_twiceEnergy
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
#print axioms E128SessionB74a.GPath.positive_weighted_choice
#print axioms E128SessionB74a.GPath.twiceEnergy_eval
#print axioms E128SessionB74a.GPath.cell_fields
#print axioms E128SessionB74a.GPath.checked_cell_energy_bound
#print axioms E128SessionB74a.GPath.checked_cell_sound
