import E128SessionB74a.GPath.Quadratic
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace E128B74aQuadraticGuard

theorem pairCoeff_expanded (f g : ℕ → ℤ) (w : Fin 11 → ℝ) :
    (∑ i : Fin 11, ∑ j : Fin 11,
      if i ≤ j then (GPathKernel.pairCoeff f g i.val j.val : ℝ) * w i * w j else 0) =
    (∑ i : Fin 11, (f i.val : ℝ) * w i) *
      (∑ j : Fin 11, (g j.val : ℝ) * w j) :=
  E128SessionB74a.GPath.evalQuad_pairCoeff f g w

end E128B74aQuadraticGuard

#check E128SessionB74a.GPath.evalQuad_pairCoeff
#print axioms E128B74aQuadraticGuard.pairCoeff_expanded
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
