import Mathlib.Combinatorics.Additive.VerySmallDoubling
import Mathlib.Tactic.LinearCombination

namespace Erdos132.ThreeAngularCosets
open Finset
open scoped Classical Pointwise goldenRatio

/-- A difference set of relative size at most 23/15 is a union of at most
three whole cosets of one finite subgroup. The ratio exceeds 3/2. -/
theorem three {G : Type*} [CommGroup G] (X : Finset G)
    (budget : 15*(X/X).card≤23*X.card) :
    ∃(H : Subgroup G) (_ : Fintype H) (Z : Finset G), Z.card≤3 ∧
      (H:Set G)*(Z:Set G)=((X/X : Finset G):Set G) := by
  classical
  have phi : (23/15:ℝ)<φ := by
    by_contra h
    have lim : φ≤23/15 := le_of_not_gt h
    have pos : (0:ℝ)≤φ+8/15 := by linarith [Real.goldenRatio_pos]
    nlinarith only [mul_nonneg (sub_nonneg.mpr lim) pos,Real.goldenRatio_sq]
  have denom : (φ-(23/15:ℝ))*((23/15:ℝ)-ψ)=41/225 := by
    linear_combination -Real.goldenRatio_mul_goldenConj+(23/15:ℝ)*Real.goldenRatio_add_goldenConj
  have cast : 15*((X/X).card:ℝ)≤23*(X.card:ℝ) := by exact_mod_cast budget
  have direct : ((X*X⁻¹).card:ℝ)≤(23/15:ℝ)*X.card := by
    have eq : X*X⁻¹=X/X := (div_eq_mul_inv X X).symm
    rw [eq]
    linarith
  have reverse : ((X⁻¹*X).card:ℝ)≤(23/15:ℝ)*X.card := by rw [mul_comm X⁻¹ X];exact direct
  obtain ⟨H,ft,Z,number,fill⟩ := Finset.doubling_lt_golden_ratio
    (A:=X) (by norm_num : (1:ℝ)<23/15) phi reverse direct
  have small : (Z.card:ℝ)≤161/41 := by
    rw [denom] at number
    convert number using 1 <;> norm_num
  have four : Z.card<4 := by exact_mod_cast (show (Z.card:ℝ)<4 by linarith)
  exact ⟨H,ft,Z,by omega,by simpa only [div_eq_mul_inv,coe_mul,coe_inv] using fill⟩

end Erdos132.ThreeAngularCosets
#print axioms Erdos132.ThreeAngularCosets.three
