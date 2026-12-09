import ThreeEllipticClusterChart
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

open WeierstrassCurve WeierstrassCurve.Affine

namespace BealCM

abbrev threeAffine {k : Type*} [Field k] (a : k) := (threeComponentCurve a).toAffine

private theorem three_shift_nonsingular {k : Type*} [Field k] [CharP k 3]
    (a b : k) (ha : a≠0) (hb : b^3+a*b=0) {x y : k}
    (h : (threeAffine a).Nonsingular x y) : (threeAffine a).Nonsingular (x+b) y := by
  letI : (threeComponentCurve a).IsElliptic := three_component_isElliptic a ha
  apply equation_iff_nonsingular.mp
  have hm := ((threeAffine a).equation_iff x y).mp h.1
  apply ((threeAffine a).equation_iff _ _).mpr
  simp [threeAffine,threeComponentCurve] at hm ⊢
  rw [add_pow_char]
  linear_combination hm-hb

/-- A wild translation acts on actual elliptic points, including infinity. -/
def threeTranslatePoint {k : Type*} [Field k] [CharP k 3]
    (a b : k) (ha : a≠0) (hb : b^3+a*b=0) : (threeAffine a).Point → (threeAffine a).Point
  | .zero => .zero
  | .some x y h => .some (x+b) y (three_shift_nonsingular a b ha hb h)

private theorem three_shift_slope {k : Type*} [Field k] [CharP k 3] [DecidableEq k]
    (a b x₁ x₂ y₁ y₂ : k) :
    (threeAffine a).slope (x₁+b) (x₂+b) y₁ y₂ = (threeAffine a).slope x₁ x₂ y₁ y₂ := by
  have h₃ : (3:k)=0 := CharP.cast_eq_zero k 3
  by_cases h : x₁=x₂
  · subst x₂; simp [Affine.slope,Affine.negY,threeAffine,threeComponentCurve,h₃]
  · have h' : x₁+b≠x₂+b := fun q => h (add_right_cancel q)
    simp [Affine.slope,h,h',add_sub_add_right_eq_sub]

private theorem three_shift_addX {k : Type*} [Field k] [CharP k 3] (a b x₁ x₂ m : k) :
    (threeAffine a).addX (x₁+b) (x₂+b) m=(threeAffine a).addX x₁ x₂ m+b := by
  have h₃ : (3:k)=0 := CharP.cast_eq_zero k 3
  simp [Affine.addX,threeAffine,threeComponentCurve]
  <;> linear_combination -b*h₃

private theorem three_shift_addY {k : Type*} [Field k] [CharP k 3] (a b x₁ x₂ y₁ m : k) :
    (threeAffine a).addY (x₁+b) (x₂+b) y₁ m=(threeAffine a).addY x₁ x₂ y₁ m := by
  simp only [Affine.addY,Affine.negAddY,three_shift_addX]
  simp [Affine.negY,threeAffine,threeComponentCurve,add_sub_add_right_eq_sub]

/-- Translation of x by a root of x³+ax preserves the actual elliptic
group law in characteristic three. -/
def threeTranslateHom {k : Type*} [Field k] [CharP k 3] [DecidableEq k]
    (a b : k) (ha : a≠0) (hb : b^3+a*b=0) : (threeAffine a).Point →+ (threeAffine a).Point where
  toFun := threeTranslatePoint a b ha hb
  map_zero' := rfl
  map_add' := by
    intro P Q
    cases P with
    | zero => simp [threeTranslatePoint]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => simp [threeTranslatePoint]
      | some x₂ y₂ h₂ =>
        have hneg (x y : k) : (threeAffine a).negY x y = -y := by
          simp [Affine.negY,threeAffine,threeComponentCurve]
        by_cases h : x₁=x₂ ∧ y₁= -y₂
        · simp [Affine.Point.add_def,Affine.Point.add,threeTranslatePoint,h,hneg]
        · simp [Affine.Point.add_def,Affine.Point.add,threeTranslatePoint,h,hneg,
            three_shift_slope,three_shift_addX,three_shift_addY]

/-- A nonidentity translation fixes only infinity, hence has no nonzero
fixed vector on any prime-power torsion group of the component. -/
theorem three_translate_fixed_iff {k : Type*} [Field k] [CharP k 3] [DecidableEq k]
    (a b : k) (ha : a≠0) (hb : b^3+a*b=0) (hn : b≠0) (P : (threeAffine a).Point) :
    threeTranslateHom a b ha hb P=P ↔ P=0 := by
  cases P with
  | zero => simp [threeTranslateHom,threeTranslatePoint]
  | some x y h => simp [threeTranslateHom,threeTranslatePoint,hn]

theorem three_translate_on_torsion {k : Type*} [Field k] [CharP k 3] [DecidableEq k]
    (a b : k) (ha : a≠0) (hb : b^3+a*b=0) (hn : b≠0) (p n : ℕ)
    (P : (threeAffine a).Point) (hp : p^n • P=0) :
    p^n • threeTranslateHom a b ha hb P=0 ∧ (threeTranslateHom a b ha hb P=P ↔ P=0) := by
  refine ⟨?_,three_translate_fixed_iff a b ha hb hn P⟩
  rw [← map_nsmul,hp,map_zero]

#print axioms threeTranslateHom
#print axioms three_translate_fixed_iff
#print axioms three_translate_on_torsion
end BealCM
