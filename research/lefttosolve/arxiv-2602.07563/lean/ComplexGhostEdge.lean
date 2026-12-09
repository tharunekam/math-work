import Mathlib

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace WastlundComplexGhostEdge

/-- A board-dependent dominating factor for all enlarged matching costs in the same board. -/
theorem costDomination (z : ℂ) (p q B : ℝ) (hp : 0 ≤ p) (hB : 0 ≤ B) (hq : 0 ≤ q)
    (hcost : p ≤ q*B) :
    ‖Complex.exp (z*(p:ℂ))‖ ≤ Real.exp ((max z.re 0*q)*B) := by
  rw [Complex.norm_exp,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  apply Real.exp_le_exp.mpr
  calc
    z.re*p ≤ max z.re 0*p := mul_le_mul_of_nonneg_right (le_max_left _ _) hp
    _ ≤ max z.re 0*(q*B) := mul_le_mul_of_nonneg_left hcost (le_max_right _ _)
    _ = _ := by ring

/-- Integrating the distinguished ghost edge directly for a complex transform parameter. -/
theorem integrateEdge (p v : ℝ) (z : ℂ) :
    (∫ x in (0:ℝ)..(v-p), z*Complex.exp (z*((p:ℂ)+(x:ℂ)))) =
      Complex.exp (z*(v:ℂ)) - Complex.exp (z*(p:ℂ)) := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => Complex.exp (z*((p:ℂ)+(y:ℂ))))
      (z*Complex.exp (z*((p:ℂ)+(x:ℂ)))) x := by
    have hc := (((hasDerivAt_id (x:ℂ)).const_add (p:ℂ)).const_mul z).cexp.comp_ofReal
    convert hc using 1 <;> simp [id] <;> ring
  have hm : Continuous (fun y : ℝ => z*Complex.exp (z*((p:ℂ)+(y:ℂ)))) := by fun_prop
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := v-p)
    (fun x _ => hd x) (hm.intervalIntegrable _ _)
  simpa using ht

end WastlundComplexGhostEdge
