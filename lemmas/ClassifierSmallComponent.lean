import Mathlib

/-!
# Arithmetic of a smallest nontrivial distance component

The variables b,c,e count line fibers of multiplicity 1,2,3 over a
minimal point component of size a. The off-component collinearity
multiplicities have sum (6-d)a and sum of squares a(a+1-d²).
Session sess-20261210-0059-a615.
-/
namespace Cage70.SmallComponent

/-- No all-one or all-three pattern for the positive line fibers.
The bound is Cauchy applied on the complement of the component. -/
theorem patterns {a b c e d : ℤ} (lo : 6 ≤ a) (hi : a ≤ 17)
    (fb : b = 0 ∨ a ≤ b) (fc : c = 0 ∨ a ≤ c) (fe : e = 0 ∨ a ≤ e)
    (total : b + 2*c + 3*e = 3*a) (pairs : 2*c + 6*e = a*d)
    (sq : 0 ≤ a * (a + 1 - d^2))
    (cs : ((6-d)*a)^2 ≤ (35-a) * (a * (a + 1 - d^2))) :
    (b = a ∧ c = a ∧ e = 0 ∧ d = 2) ∨
    (b = 0 ∧ 2*c = 3*a ∧ e = 0 ∧ d = 3) := by
  have pos : 0 < a := by omega
  have ez : e = 0 := by
    by_contra he
    have h : a*d = a*6 := by omega
    have hd := mul_left_cancel₀ pos.ne' h
    subst d
    nlinarith
  subst e
  have cp : a ≤ c := by
    by_contra hc
    have h : a*d = a*0 := by omega
    have hd := mul_left_cancel₀ pos.ne' h
    subst d
    have bad : 0 < a * ((a-5) * (a+7)) := by
      exact mul_pos pos (mul_pos (by omega) (by omega))
    nlinarith
  rcases fb with rfl | hb
  · right
    have h : a*d = a*3 := by omega
    exact ⟨rfl, by omega, rfl, mul_left_cancel₀ pos.ne' h⟩
  · left
    have h : a*d = a*2 := by omega
    exact ⟨by omega, by omega, rfl, mul_left_cancel₀ pos.ne' h⟩

/-- In the mixed pattern the two nonzero line fibers each have size a.
The dual one-fiber argument makes off-component collinearity counts even.
Here z,x,y,w count outside multiplicities 0,2,4,6 respectively. -/
theorem mixed_impossible {a z x y w : ℤ} (lo : 6 ≤ a) (hi : a ≤ 17)
    (lineRest : 2*a = 35 ∨ 3*a ≤ 35) (pointRest : z = 0 ∨ a ≤ z)
    (hy : 0 ≤ y) (hw : 0 ≤ w)
    (card : a + z + x + y + w = 35)
    (sum : 2*x + 4*y + 6*w = 4*a)
    (sq : 4*x + 16*y + 36*w = a*(a-3)) : False := by
  have amax : a ≤ 11 := by omega
  have alow : 11 ≤ a := by
    by_contra lt
    have neg : a * (a-11) < 0 := mul_neg_of_pos_of_neg (by omega) (by omega)
    nlinarith
  have ha : a = 11 := by omega
  subst a
  omega

/-- Only multiplicity two is positive: all 21 exterior points then
have exactly two collinear neighbors in the 14-point component. -/
theorem forced_split {a c z x y w : ℤ} (lo : 6 ≤ a) (hi : a ≤ 17)
    (two : 2*c = 3*a) (lineRest : c = 35 ∨ c+a ≤ 35)
    (hy : 0 ≤ y) (hw : 0 ≤ w)
    (card : a + z + x + y + w = 35)
    (sum : 2*x + 4*y + 6*w = 3*a)
    (sq : 4*x + 16*y + 36*w = a*(a-8)) :
    a = 14 ∧ c = 21 ∧ z = 0 ∧ x = 21 ∧ y = 0 ∧ w = 0 := by
  have alow : 14 ≤ a := by
    by_contra lt
    have neg : a * (a-14) < 0 := mul_neg_of_pos_of_neg (by omega) (by omega)
    nlinarith
  have ha : a = 14 := by omega
  subst a
  omega

end Cage70.SmallComponent
#print axioms Cage70.SmallComponent.patterns
#print axioms Cage70.SmallComponent.mixed_impossible
#print axioms Cage70.SmallComponent.forced_split
