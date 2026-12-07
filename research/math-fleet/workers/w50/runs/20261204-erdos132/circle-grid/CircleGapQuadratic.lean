import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Erdos132.CircleGapQuadratic

noncomputable def A (b H K : ℝ) :=
  b^2*(Real.cos H^2*Real.sin K^2-Real.sin H^2*Real.cos K^2)
noncomputable def B (a b H K : ℝ) := 2*a*b*Real.cos H*Real.sin K^2
noncomputable def C (a b H K : ℝ) :=
  a^2*Real.sin K^2+b^2*Real.sin H^2*Real.cos K^2-Real.sin K^2*Real.cos K^2

/-- H,K are half gaps; X,Y are the midpoints. The coefficient of cos X is
nonzero whenever a,b are nonzero, cos H>0 and sin K>0. -/
theorem equation (a b X Y H K : ℝ)
    (left : Real.cos (Y-K) = a+b*Real.cos (X-H))
    (right : Real.cos (Y+K) = a+b*Real.cos (X+H)) :
    A b H K*Real.cos X^2+B a b H K*Real.cos X+C a b H K=0 := by
  rw [Real.cos_sub,Real.cos_sub] at left
  rw [Real.cos_add,Real.cos_add] at right
  have cosine : Real.cos Y*Real.cos K = a+b*Real.cos X*Real.cos H := by linarith
  have sine : Real.sin Y*Real.sin K = b*Real.sin X*Real.sin H := by linarith
  have xc := Real.sin_sq_add_cos_sq X
  have yc := Real.sin_sq_add_cos_sq Y
  unfold A B C
  calc
    _ = ((a+b*Real.cos X*Real.cos H)*Real.sin K)^2 +
        ((b*Real.sin X*Real.sin H)*Real.cos K)^2 -
        (Real.sin K*Real.cos K)^2 := by
          linear_combination -(b*Real.sin H*Real.cos K)^2*xc
    _ = 0 := by
      rw [← cosine,← sine]
      linear_combination (Real.sin K*Real.cos K)^2*yc

theorem at_most_two (a b c x y z : ℝ) (linear : b ≠ 0)
    (hx : a*x^2+b*x+c=0) (hy : a*y^2+b*y+c=0) (hz : a*z^2+b*z+c=0) :
    x=y ∨ x=z ∨ y=z := by
  by_cases xy : x=y
  · exact Or.inl xy
  by_cases xz : x=z
  · exact Or.inr (Or.inl xz)
  by_cases yz : y=z
  · exact Or.inr (Or.inr yz)
  have one : (x-y)*(a*(x+y)+b)=0 := by linear_combination hx-hy
  have two : (x-z)*(a*(x+z)+b)=0 := by linear_combination hx-hz
  have first := (mul_eq_zero.mp one).resolve_left (sub_ne_zero.mpr xy)
  have second := (mul_eq_zero.mp two).resolve_left (sub_ne_zero.mpr xz)
  have ka : a*(y-z)=0 := by linear_combination first-second
  have az := (mul_eq_zero.mp ka).resolve_right (sub_ne_zero.mpr yz)
  exact False.elim (linear (by simpa [az] using first))

theorem gap_midpoints (a b H K x y z v w t : ℝ) (aa : a≠0) (bb : b≠0)
    (hh : Real.cos H≠0) (kk : Real.sin K≠0)
    (x₀ : Real.cos (v-K)=a+b*Real.cos (x-H)) (x₁ : Real.cos (v+K)=a+b*Real.cos (x+H))
    (y₀ : Real.cos (w-K)=a+b*Real.cos (y-H)) (y₁ : Real.cos (w+K)=a+b*Real.cos (y+H))
    (z₀ : Real.cos (t-K)=a+b*Real.cos (z-H)) (z₁ : Real.cos (t+K)=a+b*Real.cos (z+H)) :
    Real.cos x=Real.cos y ∨ Real.cos x=Real.cos z ∨ Real.cos y=Real.cos z := by
  apply at_most_two (A b H K) (B a b H K) (C a b H K)
  · unfold B
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) aa) bb) hh)
      (pow_ne_zero _ kk)
  · exact equation a b x v H K x₀ x₁
  · exact equation a b y w H K y₀ y₁
  · exact equation a b z t H K z₀ z₁

end Erdos132.CircleGapQuadratic
#print axioms Erdos132.CircleGapQuadratic.equation
#print axioms Erdos132.CircleGapQuadratic.at_most_two
#print axioms Erdos132.CircleGapQuadratic.gap_midpoints
