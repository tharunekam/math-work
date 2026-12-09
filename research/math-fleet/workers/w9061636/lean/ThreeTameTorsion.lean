import ThreeWildTorsion
import ThreeEllipticDifferential
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic

open WeierstrassCurve WeierstrassCurve.Affine

namespace BealCM

private theorem three_affine_changes_nonsingular {k : Type*} [Field k] [CharP k 3]
    (u a b : k) (hu : u^4=1) (ha : a≠0) (hb : b^3+a*b=0) {x y : k}
    (h : (threeAffine a).Nonsingular x y) : (threeAffine a).Nonsingular (u^2*x+b) (u^3*y) := by
  letI : (threeComponentCurve a).IsElliptic := three_component_isElliptic a ha
  apply equation_iff_nonsingular.mp
  apply ((threeAffine a).equation_iff _ _).mpr
  have hp := ((threeAffine a).equation_iff x y).mp h.1
  simp [threeAffine,threeComponentCurve] at hp ⊢
  exact three_chart_inertia_action u a b x y hu hb hp

def threeQuarticPointAction {k : Type*} [Field k] [CharP k 3]
    (u a b : k) (hu : u^4=1) (ha : a≠0) (hb : b^3+a*b=0) :
    (threeAffine a).Point → (threeAffine a).Point
  | .zero => .zero
  | .some x y h => .some (u^2*x+b) (u^3*y) (three_affine_changes_nonsingular u a b hu ha hb h)

/-- The square of a genuine order-four inertia action is elliptic negation
on all geometric points, even when translating the chosen branch centre. -/
theorem three_quartic_square_on_points {k : Type*} [Field k] [CharP k 3]
    (u a b : k) (h₂ : u^2=-1) (h₄ : u^4=1) (ha : a≠0) (hb : b^3+a*b=0)
    (P : (threeAffine a).Point) :
    threeQuarticPointAction u a b h₄ ha hb (threeQuarticPointAction u a b h₄ ha hb P) = -P := by
  cases P with
  | zero => rfl
  | some x y h =>
    have hx : u^2*(u^2*x+b)+b=x := by rw [h₂]; ring
    have hy : u^3*(u^3*y)= -y := by
      calc
        _ = (u^2)^3*y := by ring
        _ = -y := by rw [h₂]; ring
    simp [threeQuarticPointAction,hx,hy,Affine.negY,threeAffine,threeComponentCurve]

/-- The tame order-four generator has zero fixed subgroup on every odd-order
torsion group. The proof uses the actual square map on geometric points. -/
theorem three_quartic_fixed_on_odd_torsion {k : Type*} [Field k] [CharP k 3] [DecidableEq k]
    (u a b : k) (h₂ : u^2=-1) (h₄ : u^4=1) (ha : a≠0) (hb : b^3+a*b=0)
    (N : ℕ) (hN : Odd N) (P : (threeAffine a).Point) (hP : N • P=0) :
    threeQuarticPointAction u a b h₄ ha hb P=P ↔ P=0 := by
  constructor
  · intro h
    have hneg := three_quartic_square_on_points u a b h₂ h₄ ha hb P
    rw [h,h] at hneg
    have hp₂ : (2:ℕ) • P=0 := by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp hneg
    have hdiv := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hp₂)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hP)
    rw [hN.coprime_two_left.gcd_eq_one] at hdiv
    exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp hdiv)
  · rintro rfl
    rfl

/-- Specialization to the registered residual prime bound. -/
theorem registered_tame_three_fixed_torsion {k : Type*} [Field k] [CharP k 3] [DecidableEq k]
    (u a b : k) (h₂ : u^2=-1) (h₄ : u^4=1) (ha : a≠0) (hb : b^3+a*b=0)
    (p n : ℕ) (hp : p.Prime) (hp₁₁₃ : 113≤p) (P : (threeAffine a).Point) (hP : p^n • P=0) :
    threeQuarticPointAction u a b h₄ ha hb P=P ↔ P=0 :=
  three_quartic_fixed_on_odd_torsion u a b h₂ h₄ ha hb (p^n) ((hp.odd_of_ne_two (by omega)).pow n) P hP

#print axioms three_quartic_square_on_points
#print axioms three_quartic_fixed_on_odd_torsion
#print axioms registered_tame_three_fixed_torsion
end BealCM
