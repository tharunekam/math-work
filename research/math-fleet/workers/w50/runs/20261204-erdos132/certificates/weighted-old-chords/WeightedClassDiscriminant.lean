import Mathlib

namespace Erdos132.WeightedClassDiscriminant

theorem mixed_square {A B E : ℝ} (ha : 0≤A) (hb : 0<B) (he : 0≤E)
    (test : ∀ x y : ℝ, 0≤x → 0≤y → 2*B*x*y≤A*x^2+E*y^2) :
    B^2≤A*E := by
  by_cases az : A=0
  · have obs := test ((E+1)/(2*B)) 1 (by positivity) (by norm_num)
    rw [az] at obs
    have eq : 2*B*((E+1)/(2*B))=E+1 := by field_simp
    nlinarith only [obs,eq]
  · have pos : 0<A := lt_of_le_of_ne ha (Ne.symm az)
    have obs := test B A hb.le ha
    by_contra! bad
    have wrong := mul_neg_of_pos_of_neg pos (sub_neg.mpr bad)
    nlinarith only [wrong,obs]

/-- The mixed test uses real, nonnegative row weights; its conclusion is a
polynomial inequality with integer coefficients. -/
theorem necessary {j U F Z C : ℝ} (u : 0<U) (f : 0<F) (gap : C*Z<j^2)
    (weighted : ∀ a b : ℝ, 0≤a → 0≤b → j^2*(a*U+b*F)^2≤
      Z*(2*j*(a^2*U+b^2*F)+C*(2*a*b*U*F+b^2*(F^2-F)))) :
    j^2*U≤2*j*Z ∧ j^2*F≤Z*(2*j+C*(F-1)) ∧
    U*F*(j^2-C*Z)^2≤(2*j*Z-j^2*U)*(Z*(2*j+C*(F-1))-j^2*F) := by
  let A := U*(2*j*Z-j^2*U)
  let E := F*(Z*(2*j+C*(F-1))-j^2*F)
  let B := U*F*(j^2-C*Z)
  have ha : 0≤A := by
    have z := weighted 1 0 (by norm_num) (by norm_num)
    dsimp [A]
    nlinarith only [z]
  have he : 0≤E := by
    have z := weighted 0 1 (by norm_num) (by norm_num)
    dsimp [E]
    nlinarith only [z]
  have hb : 0<B := mul_pos (mul_pos u f) (sub_pos.mpr gap)
  have mixed := mixed_square ha hb he (by
    intro x y hx hy
    have z := weighted x y hx hy
    dsimp [A,E,B]
    nlinarith only [z])
  have left : j^2*U≤2*j*Z := by
    by_contra! bad
    exact (not_lt.mpr ha) (mul_neg_of_pos_of_neg u (sub_neg.mpr bad))
  have right : j^2*F≤Z*(2*j+C*(F-1)) := by
    by_contra! bad
    exact (not_lt.mpr he) (mul_neg_of_pos_of_neg f (sub_neg.mpr bad))
  refine ⟨left,right,?_⟩
  by_contra! bad
  have wrong := mul_neg_of_pos_of_neg (mul_pos u f) (sub_neg.mpr bad)
  dsimp [A,E,B] at mixed
  nlinarith only [wrong,mixed]

#print axioms mixed_square
#print axioms necessary

end Erdos132.WeightedClassDiscriminant