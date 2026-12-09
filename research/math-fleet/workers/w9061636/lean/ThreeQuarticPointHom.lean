import ThreeEllipticTorsionQuotient

open WeierstrassCurve WeierstrassCurve.Affine

namespace BealCM

private theorem scale_slope {k : Type*} [Field k] [CharP k 3] [DecidableEq k]
    (u a b x₁ x₂ y₁ y₂ : k) (hu : u^4=1) :
    (threeAffine a).slope (u^2*x₁+b) (u^2*x₂+b) (u^3*y₁) (u^3*y₂) =
      u*(threeAffine a).slope x₁ x₂ y₁ y₂ := by
  have h₀ : u≠0 := by intro h; rw [h] at hu; simpa using hu
  have h₃ : (3:k)=0 := CharP.cast_eq_zero k 3
  have hneg (x y : k) : (threeAffine a).negY x y= -y := by
    simp [Affine.negY,threeAffine,threeComponentCurve]
  have hx : u^2*x₁+b=u^2*x₂+b ↔ x₁=x₂ := by simp [h₀]
  have hy : u^3*y₁= -(u^3*y₂) ↔ y₁= -y₂ := by rw [←mul_neg]; simp [h₀]
  have hi₃ : (u^3)⁻¹=u := by
    apply inv_eq_of_mul_eq_one_right
    calc u^3*u=u^4 := by ring
         _ = 1 := hu
  have hc : u^3*(u^2)⁻¹=u := by field_simp; ring
  simp only [Affine.slope,hneg,hx,hy]
  split_ifs <;> simp only [threeAffine,threeComponentCurve,h₃,zero_mul,mul_zero,zero_add,add_zero,sub_zero]
  all_goals first
    | exact (mul_zero u).symm
    | rw [show u^3*y₁- -(u^3*y₁)=u^3*(y₁- -y₁) by ring,
        div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev,hi₃]; ring
    | rw [show u^3*y₁-u^3*y₂=u^3*(y₁-y₂) by ring,
        show u^2*x₁+b-(u^2*x₂+b)=u^2*(x₁-x₂) by ring,div_eq_mul_inv,
        div_eq_mul_inv,mul_inv_rev]
      calc
        _ = (u^3*(u^2)⁻¹)*((y₁-y₂)*(x₁-x₂)⁻¹) := by ring
        _ = _ := by rw [hc]

private theorem scale_addX {k : Type*} [Field k] [CharP k 3] (u a b x₁ x₂ m : k) :
    (threeAffine a).addX (u^2*x₁+b) (u^2*x₂+b) (u*m)=u^2*(threeAffine a).addX x₁ x₂ m+b := by
  have h₃ : (3:k)=0 := CharP.cast_eq_zero k 3
  simp [Affine.addX,threeAffine,threeComponentCurve]
  <;> linear_combination -b*h₃

private theorem scale_addY {k : Type*} [Field k] [CharP k 3] (u a b x₁ x₂ y₁ m : k) :
    (threeAffine a).addY (u^2*x₁+b) (u^2*x₂+b) (u^3*y₁) (u*m)=u^3*(threeAffine a).addY x₁ x₂ y₁ m := by
  simp only [Affine.addY,Affine.negAddY,scale_addX]
  simp [Affine.negY,threeAffine,threeComponentCurve]
  <;> ring

/-- The full quartic inertia map is an endomorphism of the actual group law,
so it preserves finite elliptic torsion and its transition maps. -/
def threeQuarticPointHom {k : Type*} [Field k] [CharP k 3] [DecidableEq k]
    (u a b : k) (hu : u^4=1) (ha : a≠0) (hb : b^3+a*b=0) :
    (threeAffine a).Point →+ (threeAffine a).Point where
  toFun := threeQuarticPointAction u a b hu ha hb
  map_zero' := rfl
  map_add' := by
    intro P Q
    cases P with
    | zero => simp [threeQuarticPointAction]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => simp [threeQuarticPointAction]
      | some x₂ y₂ h₂ =>
        have h₀ : u≠0 := by intro h; rw [h] at hu; simpa using hu
        have hneg (x y : k) : (threeAffine a).negY x y= -y := by
          simp [Affine.negY,threeAffine,threeComponentCurve]
        have hx : u^2*x₁+b=u^2*x₂+b ↔ x₁=x₂ := by simp [h₀]
        have hy : u^3*y₁= -(u^3*y₂) ↔ y₁= -y₂ := by rw [←mul_neg]; simp [h₀]
        by_cases h : x₁=x₂ ∧ y₁= -y₂
        · simp [Affine.Point.add_def,Affine.Point.add,threeQuarticPointAction,hneg,hx,hy,h]
        · simp [Affine.Point.add_def,Affine.Point.add,threeQuarticPointAction,hneg,hx,hy,h,
            scale_slope u a b x₁ x₂ y₁ y₂ hu,scale_addX,scale_addY]

/-- The tame generator conjugates the nontrivial wild translation to its
inverse on the actual elliptic point group. -/
theorem three_point_dicyclic_relation {k : Type*} [Field k] [CharP k 3] [DecidableEq k]
    (u a b s : k) (h₂ : u^2=-1) (h₄ : u^4=1) (ha : a≠0)
    (hb : b^3+a*b=0) (hs : s^3+a*s=0) (P : (threeAffine a).Point) :
    let Q := threeQuarticPointHom u a s h₄ ha hs
    let T := threeTranslateHom a b ha hb
    Q (T P)=T (T (Q P)) := by
  have h₃ : (3:k)=0 := CharP.cast_eq_zero k 3
  cases P with
  | zero => rfl
  | some x y h =>
    have hx : u^2*(x+b)+s=(u^2*x+s+b)+b := by
      rw [h₂]
      linear_combination -b*h₃
    simp [threeQuarticPointHom,threeQuarticPointAction,threeTranslateHom,threeTranslatePoint,hx]

#print axioms threeQuarticPointHom
#print axioms three_point_dicyclic_relation
end BealCM
